module

meta import DiskCovering.N30.Lower.B17.Base16.Geometry188
meta import DiskCovering.N30.Lower.B17.Base16.Geometry208
public import DiskCovering.N30.Lower.B17.Base16.Geometry218
meta import DiskCovering.N30.Lower.B17.Base16.Geometry218
public import DiskCovering.N30.Lower.B17.Base16.Geometry219
meta import DiskCovering.N30.Lower.B17.Base16.Geometry219
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Classification.BoundaryFacePrices
meta import DiskCovering.N30.Lower.Classification.BoundaryFacePrices
public import DiskCovering.N30.Lower.Classification.ThreeEdge.Physical
meta import DiskCovering.N30.Lower.Classification.ThreeEdge.Physical

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.FourNineLedger
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Classification.OwnerAreaBudget DiskCovering.N30.Lower.B16.TwoFiveStars DiskCovering.N30.Lower.B17.Base16.B16.FourNineRods
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.Individual
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)

include T in
theorem total_area (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    (∑f∈(layer M.diagram (Q M.diagram) 3 ∪ layer M.diagram (Q M.diagram) 2),debit M.diagram f)<9.27-0.594*(P.size:ℝ) := by
  have one:=T.marked.shape.faces
  have census:=T.marked.shape.partition
  have part:=T.partition
  rw [←DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq M.diagram] at one
  have inner : layer M.diagram (Q M.diagram) 3=faces M.diagram.center (originalBlock M.root) := by
    ext f;simp only [core_iff,faces,Finset.mem_filter,Finset.mem_univ,true_and,T.full]
  have innerSize : (layer M.diagram (Q M.diagram) 3).card+P.size=26 := by rw [inner];omega
  have size : ((layer M.diagram (Q M.diagram) 3).card:ℝ)+(P.size:ℝ)=26:=by exact_mod_cast innerSize
  have outerSize : (layer M.diagram (Q M.diagram) 2).card=P.size := by
    change (Finset.univ.filter (fun f:M.diagram.Face=>(f.val∩interiorSites M.diagram.center).card=2)).card=P.size
    rw [←T.full,two_count M P T.full]
  have dis : Disjoint (layer M.diagram (Q M.diagram) 3) (layer M.diagram (Q M.diagram) 2) := by
    apply Finset.disjoint_left.mpr
    intro f u v
    have l:=(Finset.mem_filter.mp u).2;have r:=(Finset.mem_filter.mp v).2;omega
  have central (f : M.diagram.Face) (h : f∈layer M.diagram (Q M.diagram) 3) : debit M.diagram f=1.3-area f upperRadius := by
    simp only [debit,base,bill,ite_eq_left h]
  have ext (f : M.diagram.Face) (h : f∈layer M.diagram (Q M.diagram) 2) : debit M.diagram f=0.706-(area f upperRadius-0.64*sector M.diagram (Finset.univ\Q M.diagram) f) := by
    have no : f∉layer M.diagram (Q M.diagram) 3:=fun c=>Finset.disjoint_left.mp dis c h
    simp only [debit,base,bill,ite_eq_right no]
  rw [Finset.sum_union dis,Finset.sum_congr rfl central,Finset.sum_congr rfl ext,
    Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const,outerSize]
  norm_num only [nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [size,DiskCovering.N30.Lower.B17.Base16.B16.TwelveAnnulus.four_nine_floor M P T hm hb]

include T in
private theorem totals (hm : M.diagram.m=30) (hb : M.diagram.B=16) (hk : P.size=12) :
    (∑f∈(layer M.diagram (Q M.diagram) 3 ∪ layer M.diagram (Q M.diagram) 2),debit M.diagram f)<14*1.3+12*0.706-24.53 := by
  have paid:=total_area M P T hm hb
  rw [hk] at paid
  norm_num at paid ⊢
  linarith only [paid]

variable {x y : Fin M.diagram.m}
local notation "F" => IncidentFace M.diagram.center y

include T in
/-- The nine true opposite links include the entire four-star in two pairs.
All seven remaining pairs use their common chord, including its exterior
aperture whenever the companion is an SSO face. -/
theorem excludes (hm : M.diagram.m=30) (hb : M.diagram.B=16) (hk : P.size=12) (xy : x≠y)
    (xd : x∈deepSites M.diagram.center) (yd : y∈deepSites M.diagram.center)
    (four : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree M.diagram x=4) (nine : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree M.diagram y=9)
    (both : (DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center x∩DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center y).card=2) : False := by
  have hU:=M.diagram.rho_lt.trans radius_lt_upperRadius
  choose G none ends using fun f : F=>DiskCovering.N30.Lower.B17.Base16.B16.DeepLinkBudget.side M.diagram f yd
  have gi:=DiskCovering.N30.Lower.B17.Base16.B16.DeepLinkBudget.distinct M.diagram G ends
  let v : F→M.diagram.Face:=Subtype.val
  let C:=(Finset.univ : Finset F).filter fun f=>x∈f.val.val
  let B:=(Finset.univ : Finset F)\C
  have shared : C.image v=DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center x∩DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center y := by
    ext f
    simp only [C,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter,mem_star]
    exact ⟨fun ⟨t,h,e⟩=>⟨e ▸ h,e ▸ t.prop⟩,fun ⟨hx,hy⟩=>⟨⟨f,hy⟩,hx,rfl⟩⟩
  have vi : Function.Injective v:=Subtype.val_injective
  have two : C.card=2 := by rw [←Finset.card_image_of_injective _ vi,shared,both]
  have yi:=mem_interiorSites.mp (Finset.mem_sdiff.mp yd).1
  have xi:=mem_interiorSites.mp (Finset.mem_sdiff.mp xd).1
  have n : (Finset.univ:Finset F).card=9 := by rw [Finset.card_univ,incident_card_eq_neighbor_card M.diagram.normalizedCover yi];exact nine
  have seven : B.card=7 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ C),n,two]
  have sep (W : Finset F) : Disjoint (W.image v) (W.image G) := by
    apply Finset.disjoint_left.mpr
    intro g l r
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp l
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp r
    exact none j ((hi.trans hj.symm) ▸ i.prop)
  have xs : C.image v ∪ C.image G=DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center x := by
    apply Finset.eq_of_subset_of_card_le
    · intro u mem
      rcases Finset.mem_union.mp mem with u|u
      · exact (Finset.mem_inter.mp (shared ▸ u)).1
      · obtain ⟨i,hit,rfl⟩:=Finset.mem_image.mp u
        exact (mem_star _ _).mpr (ends i (Finset.mem_erase.mpr ⟨xy,(Finset.mem_filter.mp hit).2⟩))
    · change (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center x).card = 4 at four
      rw [Finset.card_union_of_disjoint (sep C),Finset.card_image_of_injective _ vi,
        Finset.card_image_of_injective _ gi,two,star_card M.diagram.normalizedCover xi,four]
  have sumPair (W : Finset F) (price : M.diagram.Face→ℝ) :
      (∑i∈W,(price (v i)+price (G i)))=∑f∈W.image v∪W.image G,price f := by
    rw [Finset.sum_add_distrib,Finset.sum_union (sep W),Finset.sum_image vi.injOn,Finset.sum_image gi.injOn]
  have core (i : F) : v i∈layer M.diagram (Q M.diagram) 3 := at_deep M.diagram yd i.prop
  have area4 : (∑i∈C,(area (v i) upperRadius+area (G i) upperRadius))≤4 := by
    rw [sumPair C (fun f=>area f upperRadius),xs]
    exact (Finset.sum_le_sum (fun f _=>scaled M.diagram f hU)).trans (DiskCovering.N30.Lower.B16.Leaf.four_bound M.diagram xi four)
  have leftC (i : F) (h : i∈C) : debit M.diagram (v i)+debit M.diagram (G i)=2*1.3-(area (v i) upperRadius+area (G i) upperRadius) := by
    have p : x∈(G i).val := ends i (Finset.mem_erase.mpr ⟨xy,(Finset.mem_filter.mp h).2⟩)
    simp only [debit,base,bill,ite_eq_left (core i),ite_eq_left (at_deep M.diagram xd p)]
    ring
  have C4 : 4*1.3-4≤∑i∈C,(debit M.diagram (v i)+debit M.diagram (G i)) := by
    rw [Finset.sum_congr rfl leftC,Finset.sum_sub_distrib,Finset.sum_const,two];norm_num only [nsmul_eq_mul,Nat.cast_ofNat]
    linarith only [area4]
  have charge (i : F) : (debit M.diagram (v i)+debit M.diagram (G i))+1.05*faceAngle i≥
      if i∈C then 2*1.3*0.42-2*0.42*0.282+0.58*(debit M.diagram (v i)+debit M.diagram (G i)) else 0.909 := by
    obtain ⟨layers,garea,apex⟩:=companion M.diagram i (G i) (ends i) yd hU
    have inn:=face_upper M.diagram i hU
    have angle:=aperture M.diagram i hU
    have dom:=domain M.diagram i hU
    by_cases sp : i∈C
    · rw [ite_eq_left sp,leftC i sp]
      have price:=scalar 4 dom
      norm_num [weight,fee] at price
      change area (v i) upperRadius≤_ at inn
      linarith only [inn,garea,angle,price]
    · rw [ite_eq_right sp]
      by_cases main : G i∈layer M.diagram (Q M.diagram) 3
      · simp only [debit,base,bill,ite_eq_left main,ite_eq_left (core i)]
        have limit:=scalar 2 dom
        norm_num [weight,fee] at limit
        change area (v i) upperRadius≤_ at inn
        linarith only [inn,garea,angle,limit]
      · simp only [debit,base,bill,ite_eq_right main,ite_eq_left (core i)]
        have limit:=scalar 3 dom
        norm_num [weight,fee] at limit
        change area (v i) upperRadius≤_ at inn
        linarith only [inn,garea,angle,apex main,limit]
  let cost:=fun i : F=>debit M.diagram (v i)+debit M.diagram (G i)
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>charge i)
  change (∑i:F,if i∈C then 2*1.3*0.42-2*0.42*0.282+0.58*cost i else 0.909)≤
    ∑i:F,(cost i+1.05*faceAngle i) at all
  rw [Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_add_distrib,Finset.sum_const,
    ←Finset.mul_sum,Finset.sum_const,show (Finset.univ.filter (fun i:F=>i∉C))=B by ext i;simp [B],
    two,seven,Finset.sum_add_distrib (f := cost),←Finset.mul_sum,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.angle_sum_eq_two_pi M.diagram.normalizedCover yi] at all
  norm_num only [nsmul_eq_mul,Nat.cast_ofNat] at all
  have inside : (Finset.univ.image v∪Finset.univ.image G)⊆(layer M.diagram (Q M.diagram) 3 ∪ layer M.diagram (Q M.diagram) 2) := by
    intro f hf
    rcases Finset.mem_union.mp hf with a|b
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp a;exact Finset.mem_union_left _ (core i)
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp b
      exact Finset.mem_union.mpr (companion M.diagram i _ (ends i) yd hU).1
  have total:=Finset.sum_le_sum_of_subset_of_nonneg inside (fun f m _=>nonneg M.diagram hU m)
  rw [←sumPair Finset.univ (debit M.diagram)] at total
  change (∑i:F,cost i)≤_ at total
  change _≤∑i∈C,cost i at C4
  linarith only [all,C4,total,totals M P T hm hb hk,Real.pi_lt_d6]

end
end DiskCovering.N30.Lower.B17.Base16.B16.FourNineLedger
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Separate
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Short

def kind (ear : Bool) := if ear then Kind.disjointEar else Kind.disjointNonEar
def joint (ear : Bool) := if ear then 71 else 74
def markedFaces (ear : Bool) : List Tri := if ear then [(32,36,35)] else [(35,32,70),(32,36,71)]
def coreRods (ear : Bool) : List (List (ℕ×ℤ)) := if ear then
  (corners ((32,36,35):Tri)).map (edgeRod 70) ++ [rootRod 36 32 35 33,rootRod 35 32 36 34]
  else ((corners ((35,32,70):Tri)).map (edgeRod 72) ++ [rootRod 70 32 35 33]) ++
    ((corners ((32,36,71):Tri)).map (edgeRod 73) ++ [rootRod 71 32 36 34])

def rods (w : List ℕ) (j : ℕ) (ear : Bool) := coreRods ear ++
  ([rootRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other w false) 16 35 33,rootRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other w true) 19 36 34] ++
  ((corners (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Four.leftAt j (joint ear))).map (edgeRod (joint ear+1)) ++
   (corners (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Four.rightAt j (joint ear))).map (edgeRod (joint ear+2))))

def Checked (c : Chart) (e : Bool) : Prop :=
  c.extraRods = rods c.word c.slot e ∧ c.faceBills =
    [⟨true, markedFaces e ++ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Four.pairAt c.slot (joint e), (if e then 12 else 11)*triCap⟩,
     ⟨false, outerFaces c.word c.slot ++ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Four.pairAt c.slot (joint e), starRate 5⟩] ∧
  DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.isPatch c.word (outerFaces c.word c.slot)=true ∧ (outerFaces c.word c.slot).length=3 ∧
  DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.actual c.word false=true ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.actual c.word true=true

instance (c : Chart) (e : Bool) : Decidable (Checked c e) := by unfold Checked; infer_instance

set_option maxRecDepth 100000 in
private theorem bank : (List.finRange 125).all (fun i => [false,true].all (fun e =>
    decide ((chartAt i.val).kind = kind e → Checked (chartAt i.val) e))) = true := by native_decide

theorem read (i : Fin 125) (e : Bool) (mode : (chartAt i.val).kind=kind e) : Checked (chartAt i.val) e :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp bank i (List.mem_finRange i)) e
    (by cases e <;> decide)) mode

private theorem zeros : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords.all (fun w => (List.range 11).all (fun j =>
    decide (w[j]! = 0 → j=3 ∨ j=5))) = true := by native_decide

theorem zero_adjacent {w : List ℕ} (hw : w∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords) {j : ℕ} (hj : j<11)
    (zero : w[j]! = 0) : j=3 ∨ j=5 :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp zeros w hw) j (List.mem_range.mpr hj)) zero

def exceptional₀ := [1,2,2,0,3,0,2,1,2,1,2]
def exceptional₁ := [1,2,1,1,3,0,2,1,2,1,2]

private theorem tips : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords.all (fun w => [false,true].all (fun plus =>
    decide (w=exceptional₀ ∨ w=exceptional₁ ∧ plus=true) ||
    (List.finRange 33).any (fun i => decide (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.key i=(w,if plus then 6 else 5)))))=true := by native_decide

theorem deep_word {w : List ℕ} (word : w∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords) (plus : Bool)
    (absent : ¬∃ i : Fin 33, DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.key i=(w,if plus then 6 else 5)) :
    w=exceptional₀ ∨ w=exceptional₁ ∧ plus=true := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp tips w word) plus
    (by cases plus <;> decide)) with stop | found
  · exact of_decide_eq_true stop
  · obtain ⟨i,_,yes⟩ := List.any_eq_true.mp found
    exact (absent ⟨i,of_decide_eq_true yes⟩).elim

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Separate
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Short
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg ((Classification.MinimumStress.original M).val) → ℝ}
variable {C : MinimumCell M w} {h : C.band = .six} {P f g}
variable {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B) = 16)
local notation "V" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb
local notation "W" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev
local notation "Z" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M R K hb

/-- The two true flanks of a shell slot coincide when there is only one
original inner face. In particular its three labels, in order, are forced. -/
theorem unique_inner (hk : R.K = 11) {j : ℕ} (hj : j < 11)
    (one : (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.innerStar R (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j)).card = 1) :
    ∃ e : (((Classification.MinimumStress.original M).val).Face), e ∉ collarSet R ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.Signed M R (rev:=rev) hb (earFace j) e := by
  let v := fun t : ℕ => R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev t)
  have pl : before j < 11 := Nat.mod_lt _ (by decide)
  have nx : after j < 11 := Nat.mod_lt _ (by decide)
  have diff : after j ≠ before j ∧ after j ≠ j := by dsimp only [after,before]; omega
  have prev : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev (before j + 1) = DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j := by
    rw [← DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.cycleIndex R rev (before j+1)]
    congr 1
    rw [hk]
    dsimp only [before]
    omega
  have next : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev (j+1) = DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev (after j) := by
    rw [after, ← hk, DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.cycleIndex]
  obtain ⟨l,y,lin,lm⟩ := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.chart_edge R rev (before j)
  obtain ⟨r,z,rin,rm⟩ := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.chart_edge R rev j
  rw [prev] at lm
  rw [next] at rm
  have lmem : l ∈ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.innerStar R (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j) := Finset.mem_sdiff.mpr
    ⟨(mem_star _ _).mpr (by rw [mark_names lm]; simp),lin⟩
  have rmem : r ∈ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.innerStar R (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j) := Finset.mem_sdiff.mpr
    ⟨(mem_star _ _).mpr (by rw [mark_names rm]; simp),rin⟩
  have eq := Finset.card_le_one_iff.mp one.le lmem rmem
  have tag := congrArg Subtype.val eq
  rw [mark_names lm,mark_names rm] at tag
  have third : v (after j) ∈ ({v (before j), v j, y} : Finset _) := by rw [tag]; simp [v]
  simp only [Finset.mem_insert,Finset.mem_singleton] at third
  have yval := (third.resolve_left (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.slot_apart M R (by omega) (by omega) diff.1)).resolve_left
    (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.slot_apart M R (by omega) (by omega) diff.2)
  refine ⟨l,lin,?_⟩
  change Mark (Classification.MinimumStress.original M).val rev l (V (middle (before j))) (V (middle j)) (V (middle (after j)))
  simp only [middle, DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shell_name]
  dsimp only [v] at yval
  rw [yval]
  exact lm

/-- Identify original faces by their sets of three site labels. This works
also for lists containing both collar and inner faces. -/
theorem record_faces (hk : R.K = 11) (z : Site → Point)
    (collar : ∀ u : Site, u.val < 70 → z u = Z u) (ts : List Tri) (fallback : (((Classification.MinimumStress.original M).val).Face))
    (valid : ∀ t ∈ ts, ∀ v ∈ corners t, DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.memberSite R.K v = true)
    (namedFaces : ∀ t ∈ ts, ∃ e : (((Classification.MinimumStress.original M).val).Face), DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.Signed M R (rev:=rev) hb t e)
    (nodup : (ts.map DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.labelsOf).Nodup) :
    ∃ L : RealFaces M z rev ts, L.site = V := by
  let label := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.label M R (rev:=rev) hb
  let face (t : Tri) := if h : t ∈ ts then (namedFaces t h).choose else fallback
  have marks (t : Tri) (ht : t ∈ ts) : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.Signed M R (rev:=rev) hb t (face t) := by
    simpa only [face,dite_eq_left ht] using (namedFaces t ht).choose_spec
  have within (t : Tri) (ht : t ∈ ts) {i : ℕ} (hit : i ∈ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.labelsOf t) :
      i ∈ Finset.range (16+R.K) := by
    obtain ⟨v,mem,rfl⟩ := Finset.mem_image.mp hit
    exact Finset.mem_range.mpr (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.source_site M R K hb (valid t ht v (List.mem_toFinset.mp mem))).1
  have pic (t : Tri) (ht : t ∈ ts) : (face t).val = (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.labelsOf t).image label := by
    rw [named M (marks t ht)]
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.labelsOf,corners,List.toFinset_cons,List.toFinset_nil,Finset.image_insert,
      Finset.image_empty,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.vertex,label]
    ext; simp
  have recover (t u : Tri) (ht : t ∈ ts) (hu : u ∈ ts)
      (sub : (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.labelsOf t).image label ⊆ (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.labelsOf u).image label) :
      DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.labelsOf t ⊆ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.labelsOf u := by
    intro i hi
    obtain ⟨k,hk',eq⟩ := Finset.mem_image.mp (sub (Finset.mem_image_of_mem label hi))
    exact (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.label_inj M R (rev:=rev) hb (within u hu hk') (within t ht hi) eq) ▸ hk'
  have distinct : (ts.map face).Nodup := by
    apply List.Nodup.map_on _ (List.Nodup.of_map DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.labelsOf nodup)
    intro t ht u hu eq
    have same := congrArg Subtype.val eq
    rw [pic t ht,pic u hu] at same
    exact List.inj_on_of_nodup_map nodup ht hu (Finset.Subset.antisymm
      (recover t u ht hu same.le) (recover u t hu ht same.ge))
  refine ⟨⟨V, face, marks, ?_, distinct⟩, rfl⟩
  intro t ht v mem
  have ok := valid t ht v mem
  have small : v < 70 := by
    rcases Bool.or_eq_true_iff.mp ok with owner | shell
    · obtain ⟨_,upper⟩ := of_decide_eq_true owner
      omega
    · obtain ⟨j,hj,eq⟩ := List.any_eq_true.mp shell
      have lim := List.mem_range.mp hj
      rw [of_decide_eq_true eq]
      dsimp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellNode]
      split_ifs <;> omega
  exact (collar (node v) (by change v % 96 < 70; rw [Nat.mod_eq_of_lt (by omega)]; exact small)).trans
    (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.source_site M R K hb ok).2

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Short
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.QuadArea
open DiskCovering.Geometry.Rod (orient orient_reverse)
open DiskCovering.Geometry.Basic (cross sqNorm sqNorm_nonneg vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.TwoFiveStars
open Classification.BoundaryFacePrices Classification.OwnerAreaBudget
noncomputable section

def chordPrice (t : ℝ) := (1-3*t^2)/(4*t*(3-t^2))

/-- Signed area of a three-edge cut, with the chord joining its endpoints.
Completing the two vector squares retains the actual lengths of all three rods. -/
theorem chain (a p s b : Point) {t : ℝ} (pos : 0<t) (small : t^2<3) :
    Classification.ThreeEdge.cutArea a p s b≤(sqDist a p+sqDist p s+sqDist s b)/(4*t)-
      chordPrice t*sqDist a b := by
  let u := vsub p a
  let v := vsub s a
  let w := vsub b a
  let c := 3-t^2
  have positive : 0<c := sub_pos.mpr small
  let P : Point := (u.1-(v.1+t*v.2)/2,u.2-(v.2-t*v.1)/2)
  let S : Point := (v.1-2*(w.1+t*w.2)/c,v.2-2*(w.2-t*w.1)/c)
  have identity : sqDist a p+sqDist p s+sqDist s b-4*t*Classification.ThreeEdge.cutArea a p s b-
      (1-3*t^2)/c*sqDist a b = 2*sqNorm P+(c/2)*sqNorm S := by
    dsimp only [u,v,w,P,S,sqDist,sqNorm,Classification.ThreeEdge.cutArea,vsub,cross]
    field_simp [positive.ne']; dsimp only [c]; ring
  have nonneg := add_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (sqNorm_nonneg P))
    (mul_nonneg (half_pos positive).le (sqNorm_nonneg S))
  have eq : (1-3*t^2)/c=4*t*chordPrice t := by
    dsimp only [chordPrice,c] at positive ⊢
    field_simp [pos.ne',positive.ne']
  apply (mul_le_mul_iff_right₀ (show 0<4*t by positivity)).mp
  rw [←identity,eq] at nonneg
  rw [mul_sub,mul_div_cancel₀ _ (show 4*t≠0 by positivity)]
  linarith only [nonneg]

theorem chain_abs (a p s b : Point) {t : ℝ} (pos : 0<t) (small : t^2<3) :
    |Classification.ThreeEdge.cutArea a p s b|≤(sqDist a p+sqDist p s+sqDist s b)/(4*t)-chordPrice t*sqDist a b := by
  apply abs_le.mpr
  refine ⟨?_,chain a p s b pos small⟩
  have reverse := chain b s p a pos small
  have flipped : Classification.ThreeEdge.cutArea b s p a= -Classification.ThreeEdge.cutArea a p s b := by
    dsimp [Classification.ThreeEdge.cutArea,cross];ring
  rw [flipped,sqDist_swap b s,sqDist_swap s p,sqDist_swap p a,sqDist_swap b a] at reverse
  rw [show sqDist s b + sqDist p s + sqDist a p = sqDist a p + sqDist p s + sqDist s b by ring] at reverse
  linarith only [reverse]

/-- A triangle sharing the priced physical edge can pay its whole tax or a
fraction of it. The two witness tangents use the same actual edge length. -/
theorem face_charge {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) {a b : Fin D.m} (ne : a≠b) (ha : a∈f.val) (hb : b∈f.val)
    {t e : ℚ} (positive : 0<t) (weight : 0<e) :
    sqDist (D.center a) (D.center b)/(4*(t:ℝ))+(e:ℝ)*D.rho^2*area f D.rho ≤
      (1/(t:ℝ)+(e:ℝ)+(e:ℝ)^2*t/(4+2*(e:ℝ)*t))*D.rho^2 := by
  let v : ℚ := 1+2/(e*t)
  let u : ℚ := v+1/v
  have vp : 0<v := by dsimp [v];positivity
  have up : 0<u := by dsimp [u];positivity
  have inv : 1/u≤1/v := one_div_le_one_div_of_le vp (le_add_of_nonneg_right (by positivity : 0≤1/v))
  have slope : 1/(4*t)+e*coefficient 2 u≤0 := by
    have c : 8*coefficient 2 u=1+1/u-u := by unfold coefficient; ring
    have unit : 1+1/v-u= -2/(e*t) := by rw [show 1+1/v-u=1-v by dsimp only [u];ring];dsimp only [v];ring
    have hs : 8*coefficient 2 u ≤ -2/(e*t) := by linarith only [c,inv,unit]
    have scaled := mul_le_mul_of_nonneg_left hs weight.le
    have cancel : e*(-2/(e*t))= -2/t := by field_simp [weight.ne',positive.ne']
    rw [cancel] at scaled
    rw [show 1/(4*t)=(1/t)/4 by field_simp [positive.ne']]
    rw [div_eq_mul_inv] at scaled ⊢
    rw [one_div]
    linarith only [scaled]
  have offset : e*intercept 2 u=1/t+e+e^2*t/(4+2*e*t) := by
    dsimp [intercept,u,v]
    field_simp [positive.ne',weight.ne',vp.ne',show 4+2*e*t≠0 by positivity,
      show e*t+2≠0 by positivity]; ring
  obtain ⟨c,hc,ca,cb⟩ := face_exists_third_label f a b
  let z:=sqDist (D.center a) (D.center b)
  have both {i j : Fin D.m} (hi : i∈f.val) (hj : j∈f.val) :
      orient (D.center i) (D.center j) (D.center c)≤
        2*(intercept 2 u:ℝ)*D.rho^2+2*(coefficient 2 u:ℝ)*sqDist (D.center i) (D.center j) :=
    cap (D.witness f) _ _ _ (by decide : (0:ℚ)<2) up (D.witness_rods f hi) (D.witness_rods f hj) (D.witness_rods f hc)
  have bound : |orient (D.center a) (D.center b) (D.center c)|≤2*(intercept 2 u:ℝ)*D.rho^2+
      2*(coefficient 2 u:ℝ)*z := by
    apply abs_le.mpr
    refine ⟨?_,both ha hb⟩
    have neg := both hb ha
    rw [orient_reverse,sqDist_swap] at neg
    linarith only [neg]
  have hr := positive_radius D
  have fixed : (2*D.rho^2)*area f D.rho=|orient (D.center a) (D.center b) (D.center c)| := by
    rw [named_area ha hb hc ne ca.symm cb.symm,mul_div_cancel₀ _ (by positivity : 2*D.rho^2≠0)]
  have realSlope : 1/(4*(t:ℝ))+(e:ℝ)*(coefficient 2 u:ℝ)≤0 := by exact_mod_cast slope
  have realOff : (e:ℝ)*(intercept 2 u:ℝ)=1/(t:ℝ)+(e:ℝ)+(e:ℝ)^2*t/(4+2*(e:ℝ)*t) := by exact_mod_cast offset
  have drop := mul_nonpos_of_nonpos_of_nonneg realSlope (show 0≤z by dsimp [z,sqDist];positivity)
  have total := mul_le_mul_of_nonneg_left bound (Rat.cast_nonneg.mpr weight.le)
  rw [←fixed] at total
  rw [←realOff]
  change z/(4*(t:ℝ))+(e:ℝ)*D.rho^2*area f D.rho≤_
  ring_nf at drop total ⊢
  linarith only [total,drop]

/-- The residual inner face pays one full tax on the root and the face
on a chosen external leg pays half. This amount uses one physical three-chain. -/
theorem paid_chain {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {i j : Fin D.B}
    (P : Classification.ThreeEdge.Chain D i j) (root leg : D.Face) (pr : P.p∈root.val) (sr : P.s∈root.val)
    (flank : (D.boundary.owner i∈leg.val ∧ P.p∈leg.val) ∨ (P.s∈leg.val ∧ D.boundary.owner j∈leg.val)) {t : ℚ} (pos : 0<t) (small : t≤7/12) :
    let a:=D.center (D.boundary.owner i)
    let p:=D.center P.p
    let s:=D.center P.s
    let b:=D.center (D.boundary.owner j)
    |Classification.ThreeEdge.cutArea a p s b| - D.rho^2*(tax D.rho root + tax D.rho leg/2) ≤
      (3/(t:ℝ)-3/10)*D.rho^2-chordPrice t*sqDist a b := by
  have tpos : (0:ℝ) < (t:ℝ) := Rat.cast_pos.mpr pos
  have tcap : (t:ℝ)≤7/12 := by have h := (Rat.cast_le (K := ℝ)).mpr small; push_cast at h; exact h
  have ch := chain_abs (D.center (D.boundary.owner i)) (D.center P.p) (D.center P.s)
    (D.center (D.boundary.owner j)) tpos (by nlinarith only [mul_nonneg tpos.le (sub_nonneg.mpr tcap),tcap])
  have rootPay := face_charge D root P.middle.1 pr sr pos (by norm_num : (0:ℚ)<1)
  have bound₁ : (t:ℝ)/(4+2*t)≤7/62 := by apply (div_le_iff₀ (by positivity)).mpr;linarith only [tcap]
  have bound₂ : (1/2:ℝ)^2*t/(4+2*(1/2:ℝ)*t)≤7/220 := by apply (div_le_iff₀ (by positivity)).mpr;linarith only [tcap]
  have constant : 1+1/2+(t:ℝ)/(4+2*t)+(1/2:ℝ)^2*t/(4+2*(1/2:ℝ)*t)+3/10 ≤3*maximumArea/2 := by
    linarith only [bound₁,bound₂,maximum_lower]
  have capCost := mul_le_mul_of_nonneg_right constant (sq_nonneg D.rho)
  dsimp only
  norm_num only [Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,one_pow,one_mul,mul_one] at rootPay
  unfold tax
  rw [add_div, add_div] at ch
  rw [show (4 + 2 * (1 / 2 : ℝ) * (t : ℝ)) = 4 + t by ring] at capCost
  rcases flank with ⟨ol,pl⟩|⟨sl,ol⟩
  · have legPay := face_charge D leg P.left.1 ol pl pos (by norm_num : (0:ℚ)<1/2)
    have far := div_le_div_of_nonneg_right (Classification.ShortCaps.rod D P.right) (show 0≤4*(t:ℝ) by positivity)
    norm_num only [Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,one_pow,one_mul,mul_one] at legPay
    rw [show (2 * D.rho) ^ 2 / (4 * (t : ℝ)) = (1 / (t : ℝ)) * D.rho ^ 2 by field_simp [tpos.ne']; ring] at far
    ring_nf at ch rootPay legPay far capCost ⊢
    linarith only [ch,rootPay,legPay,far,capCost]
  · have legPay := face_charge D leg P.right.1 sl ol pos (by norm_num : (0:ℚ)<1/2)
    have far := div_le_div_of_nonneg_right (Classification.ShortCaps.rod D P.left) (show 0≤4*(t:ℝ) by positivity)
    norm_num only [Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,one_pow,one_mul,mul_one] at legPay
    rw [show (2 * D.rho) ^ 2 / (4 * (t : ℝ)) = (1 / (t : ℝ)) * D.rho ^ 2 by field_simp [tpos.ne']; ring] at far
    ring_nf at ch rootPay legPay far capCost ⊢
    linarith only [ch,rootPay,legPay,far,capCost]

end
end DiskCovering.N30.Lower.B17.Base16.B16.QuadArea
end
