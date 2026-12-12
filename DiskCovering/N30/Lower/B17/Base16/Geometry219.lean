module

public import DiskCovering.N30.Lower.B16.Leaf.Area
meta import DiskCovering.N30.Lower.B16.Leaf.Area
meta import DiskCovering.N30.Lower.B16.StarAngleSupport
public import DiskCovering.N30.Lower.B17.Base16.Geometry012
meta import DiskCovering.N30.Lower.B17.Base16.Geometry012
public import DiskCovering.N30.Lower.B17.Base16.Geometry215
meta import DiskCovering.N30.Lower.B17.Base16.Geometry215
public import DiskCovering.N30.Lower.B17.Base16.Geometry218
meta import DiskCovering.N30.Lower.B17.Base16.Geometry218
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.FourNineRods
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.N30.Lower.B16.StarAngleSupport Classification.OwnerAreaBudget DiskCovering.N30.Lower.B16.TwoFiveStars
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

def weight : Fin 5→ℚ := ![0,0.64,0.525,0.845,1.25]
def fee : Fin 5→ℚ := ![1.3,0.706,0.801,0.548,0.282]

theorem checked : ∀i:Fin 5,check (-(weight i)) (fee i) 20 0 (13/4)=true := by native_decide

theorem scalar (i : Fin 5) {a : ℝ} (h : a∈Set.Icc 0 Real.pi) :
    faceSupport a-(weight i:ℝ)*a≤(fee i:ℝ) := by
  have s:=check_sound 20 (checked i) (x:=a)
    (show ((0:ℚ):ℝ)≤a ∧ a≤((13/4:ℚ):ℝ) by norm_num;exact ⟨h.1,by linarith only [h.2,Real.pi_lt_d2]⟩)
  simpa only [Rat.cast_neg,neg_mul,sub_eq_add_neg] using s

variable {n : ℕ} {r : ℝ} (D : RadialStrictVoronoiCover n r) {y : Fin D.m}
local notation "F" => IncidentFace D.center y

theorem scaled (f : D.Face) (hU : D.rho<upperRadius) : area f upperRadius≤area f D.rho :=
  div_le_div_of_nonneg_left (abs_nonneg _) (by have := positive_radius D;positivity)
    (by have hr:=pow_le_pow_left₀ D.radius_nonneg hU.le 2;linarith only [hr])

theorem all_faces (f : D.Face) (hU : D.rho<upperRadius) : area f upperRadius≤1.3 := by
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0<f.val.card by rw [f.card];decide)
  have s:=scalar 0 (angle_domain hx)
  norm_num [fee,weight] at s ⊢
  exact (scaled D f hU).trans ((face_bound D.normalizedCover (positive_radius D) f hx).trans s)

def bill (f : D.Face) := if f∈layer D (Q D) 3 then area f upperRadius else
    area f upperRadius-0.64*sector D (Finset.univ\Q D) f

def base (f : D.Face) : ℝ := if f∈layer D (Q D) 3 then 1.3 else 0.706

def debit (f : D.Face) := base D f-bill D f

theorem nonneg (hU : D.rho<upperRadius) {f : D.Face} (mem : f∈layer D (Q D) 3∪layer D (Q D) 2) :
    0≤debit D f := by
  by_cases c : f∈layer D (Q D) 3
  · simp only [debit,base,bill,ite_eq_left c,sub_nonneg]
    exact all_faces D f hU
  · have ring:=(Finset.mem_union.mp mem).resolve_left c
    simp only [debit,base,bill,ite_eq_right c,sub_nonneg]
    apply two_face D 0.64 0.706 _ (by norm_num [upperRadius,upperRadiusQ]) hU.le ring
    intro a ha
    simpa [weight,fee] using scalar 1 ha

def CAngle (f : F) := Real.arcsin (oppositeLength f/(2*upperRadius))

theorem domain (f : F) (hU : D.rho<upperRadius) : CAngle D f∈Set.Icc 0 Real.pi := by
  have r:=normalized_chord_mem D.normalizedCover (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le f
  exact ⟨Real.arcsin_nonneg.mpr r.1,by dsimp only [CAngle];linarith only [Real.arcsin_le_pi_div_two (oppositeLength f/(2*upperRadius)),Real.pi_pos]⟩

theorem aperture (f : F) (hU : D.rho<upperRadius) : CAngle D f≤faceAngle f :=
  edge_arcsin_le D.normalizedCover (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le f

theorem face_upper (f : F) (hU : D.rho<upperRadius) : area f.val upperRadius≤faceSupport (CAngle D f) := by
  let d:=oppositeLength f/(2*upperRadius)
  have ur : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have r:=normalized_chord_mem D.normalizedCover ur hU.le f
  have cap:=chord_capacity D.normalizedCover ur hU.le f 0
  have gap:=mul_nonneg r.1 (Real.sqrt_nonneg (1-d^2))
  have step : d*(1-Real.sqrt (1-d^2))≤d*(1+Real.sqrt (1-d^2)) := by linarith only [gap]
  change area f.val upperRadius+0*faceAngle f≤chordCapacity 0 d at cap
  change _≤faceSupport (Real.arcsin d)
  simpa only [chordCapacity,zero_mul,add_zero,max_eq_left step,faceSupport,
    Real.sin_arcsin (by linarith only [r.1] : -1≤d) r.2,Real.cos_arcsin] using cap

/-- The face across the link is charged at its actual third vertex. Both
opposite angles control the same sine-law aperture on the shared rod. -/
theorem companion (f : F) (g : D.Face) (ends : otherSet f⊆g.val) (deep : y∈deepSites D.center)
    (hU : D.rho<upperRadius) :
    (g∈layer D (Q D) 3 ∨ g∈layer D (Q D) 2) ∧ area g upperRadius≤faceSupport (CAngle D f) ∧
      (g∉layer D (Q D) 3 → CAngle D f≤sector D (Finset.univ\Q D) g) := by
  let a:=other f 0
  let b:=other f 1
  obtain ⟨x,hx,xa,xb⟩:=face_exists_third_label g a b
  let t : IncidentFace D.center x:=⟨g,hx⟩
  have outside : x∉otherSet f := by rw [DiskCovering.N30.Lower.B17.Base16.B16.DeepLinkBudget.without D];simp [a,b,xa,xb]
  have subs : otherSet f⊆otherSet t := fun v hv=>Finset.mem_erase.mpr ⟨fun e=>outside (e ▸ hv),ends hv⟩
  have same:=DiskCovering.N30.Lower.B17.Base16.B16.DeepLinkBudget.shared_length D f t (Finset.eq_of_subset_of_card_le subs (by rw [other_card,other_card]))
  have eq : CAngle D f=CAngle D t := congrArg (fun v:ℝ=>Real.arcsin (v/(2*upperRadius))) same
  have outer (i : Fin 2) : other f i∈Q D := by
    obtain ⟨zi,ds⟩:=Finset.mem_sdiff.mp deep
    exact deep_neighbor_interior zi ds (Classification.NineShellEars.face_adjacent D f.val (other_ne f i).symm f.prop (other_mem f i))
  have mem : ({a,b}:Finset _)⊆g.val∩Q D := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨Finset.mem_inter.mpr ⟨ends (by rw [DiskCovering.N30.Lower.B17.Base16.B16.DeepLinkBudget.without D];simp [a]),outer 0⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨ends (by rw [DiskCovering.N30.Lower.B17.Base16.B16.DeepLinkBudget.without D];simp [b]),outer 1⟩)⟩
  have lower:=Finset.card_le_card mem
  rw [Finset.card_pair (other_distinct f)] at lower
  have upper:=Finset.card_le_card (show g.val∩Q D⊆g.val from Finset.inter_subset_left)
  rw [g.card] at upper
  have layers : g∈layer D (Q D) 3 ∨ g∈layer D (Q D) 2 := by
    simp only [layer,Finset.mem_filter,Finset.mem_univ,true_and];omega
  refine ⟨layers,eq.symm ▸ face_upper D t hU,?_⟩
  intro noncentral
  have two:=(Finset.mem_filter.mp (layers.resolve_left noncentral)).2
  have both:=Finset.eq_of_subset_of_card_le mem (by rw [two,Finset.card_pair (other_distinct f)])
  have xOut : x∉Q D := fun h=>outside (by rw [DiskCovering.N30.Lower.B17.Base16.B16.DeepLinkBudget.without D,both];exact Finset.mem_inter.mpr ⟨hx,h⟩)
  have all:=Finset.card_sdiff_add_card_inter g.val (Q D)
  have one : (g.val∩(Finset.univ\Q D)).card=1 := by
    rw [←Finset.inter_sdiff_assoc,Finset.inter_univ];have n:=g.card;omega
  have only : g.val∩(Finset.univ\Q D)={x} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hx,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,xOut⟩⟩))
    (by rw [one,Finset.card_singleton])).symm
  rw [sector_on,only,Finset.sum_singleton,eq,angleAt,dite_eq_left hx]
  exact aperture D t hU

end
end DiskCovering.N30.Lower.B17.Base16.B16.FourNineRods
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Chord
open DiskCovering.N30.Lower.B16.LongCells (kind)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Short

def firstFace (j : ℕ) : Tri := (middle (before j),middle j,32)
def lastFace (j : ℕ) : Tri := (32,middle j,middle (after j))
def innerFaces (j : ℕ) := [firstFace j,lastFace j]

def rods (w : List ℕ) (j : ℕ) := [rootRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other w false) 16 35 33,
  rootRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other w true) 19 36 34] ++
  ((corners (firstFace j)).map (edgeRod 70) ++ ((corners (lastFace j)).map (edgeRod 71) ++
    (if j = 2 then [rootRod (middle j) 32 35 33] else [])))

def Checked (c : Chart) : Prop :=
  c.extraRods = rods c.word c.slot ∧ c.faceBills =
    [⟨true,innerFaces c.slot,13*triCap⟩,
     ⟨false,outerFaces c.word c.slot ++ innerFaces c.slot,starRate 5⟩] ∧
  DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.isPatch c.word (outerFaces c.word c.slot) = true ∧
  (outerFaces c.word c.slot ++ innerFaces c.slot).length = 5 ∧
  DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.actual c.word false = true ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.actual c.word true = true ∧
  (innerFaces c.slot).all (fun t => (corners t).all (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.memberSite 11)) = true ∧
  ((outerFaces c.word c.slot ++ innerFaces c.slot).map DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.labelsOf).Nodup

instance (c : Chart) : Decidable (Checked c) := by unfold Checked; infer_instance

set_option maxRecDepth 100000 in
private theorem bank : (List.finRange 125).all (fun i =>
    decide ((chartAt i.val).kind = .chordFirst → Checked (chartAt i.val))) = true := by native_decide

theorem read (i : Fin 125) (mode : (chartAt i.val).kind = .chordFirst) : Checked (chartAt i.val) :=
  of_decide_eq_true (List.all_eq_true.mp bank i (List.mem_finRange i)) mode

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Chord
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Four
open DiskCovering.N30.Lower.B16.LongCells (kind)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Short

def leftAt (j y : ℕ) : Tri := (middle (before j),middle j,y)
def rightAt (j y : ℕ) : Tri := (y,middle j,middle (after j))
def pairAt (j y : ℕ) := [leftAt j y,rightAt j y]
abbrev firstFace (j : ℕ) := leftAt j 70
abbrev lastFace (j : ℕ) := rightAt j 70
abbrev innerFaces (j : ℕ) := pairAt j 70
def rods (w : List ℕ) (j : ℕ) := [rootRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other w false) 16 35 33,
  rootRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other w true) 19 36 34] ++
  ((corners (firstFace j)).map (edgeRod 71) ++ ((corners (lastFace j)).map (edgeRod 72) ++
    [if j=3 then rootRod 70 32 35 33 else rootRod 70 32 36 34]))

def Checked (c : Chart) : Prop := (c.slot=3 ∨ c.slot=5) ∧
  c.extraRods = rods c.word c.slot ∧ c.faceBills =
    [⟨true,innerFaces c.slot,13*triCap⟩,
     ⟨false,outerFaces c.word c.slot ++ innerFaces c.slot,4⟩] ∧
  DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.isPatch c.word (outerFaces c.word c.slot) = true ∧
  (outerFaces c.word c.slot).length=2 ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.actual c.word false = true ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.actual c.word true = true

instance (c : Chart) : Decidable (Checked c) := by unfold Checked; infer_instance

set_option maxRecDepth 100000 in
private theorem bank : (List.finRange 125).all (fun i => let c := chartAt i.val
    decide ((c.kind=.plain ∧ c.degree=4 ∧ c.word[c.slot]! = 0) → Checked c)) = true := by native_decide

theorem read (i : Fin 125) (mode : (chartAt i.val).kind=.plain) (four : (chartAt i.val).degree=4)
    (zero : (chartAt i.val).word[(chartAt i.val).slot]! = 0) : Checked (chartAt i.val) :=
  of_decide_eq_true (List.all_eq_true.mp bank i (List.mem_finRange i)) ⟨mode,four,zero⟩

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Four
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

/-- The selected rods are either a true vertex/witness incidence or the
opposite-site rod of a specified original unit root. -/
inductive OriginalRod (z : Site → Point) (rev : Bool) : List (ℕ × ℤ) → Prop where
  | incident (w i : ℕ) (f : (((Classification.MinimumStress.original M).val).Face)) (v : Fin (((Classification.MinimumStress.original M).val).m)) (hit : v ∈ f.val)
      (hw : z (node w) = witness M rev f) (hi : z (node i) = placed M rev v) :
      OriginalRod z rev [(w,1),(i,-1)]
  | opposite (o i j w : ℕ) {a b d u v t : Fin (((Classification.MinimumStress.original M).val).m)} (root : Double.Source.Root M rev a b d)
      {f : (((Classification.MinimumStress.original M).val).Face)} (edge : (if rev then (v,u) else (u,v)) ∈ directedEdges (positiveTriangle root.face))
      (back : Mark (Classification.MinimumStress.original M).val rev f v u t)
      (ho : z (node o) = placed M rev t) (hi : z (node i) = placed M rev u)
      (hj : z (node j) = placed M rev v) (hw : z (node w) = witness M rev root.face) :
      OriginalRod z rev [(o,1),(i,-1),(j,-1),(w,1)]

variable {M} in
theorem OriginalRod.paid {z rev rs} (rod : OriginalRod M z rev rs) :
    Fits z (optimalRadius M.count) (chargeRod (rs.map (fun e => (node e.1, e.2)))) := by
  cases rod with
  | incident w i f v hit hw hi =>
    simp only [Fits, chargeRod, List.map, DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, Rat.cast_one, zero_add]
    change valuation z (formRod (leg (node w) (node i))) ≤ 8*(optimalRadius M.count^2*1)
    rw [distance, hw, hi]
    have h := cap_leg M rev f hit
    push_cast at h ⊢
    linarith only [h]
  | opposite o i j w root edge back ho hi hj hw =>
    have value : valuation z (formRod [(node o,1),(node i,-1),(node j,-1),(node w,1)]) =
        8 * sqDist (z (node o)) (SixRing.Bank.other (z (node i)) (z (node j)) (z (node w))) := by
      dsimp only [valuation, formRod]
      rw [incidence_value]
      simp [DiskCovering.N30.Lower.B16.Individual.Hermitian.Incidence.cost, linear, SixRing.Bank.other, sqDist]
      ring
    simp only [Fits, chargeRod, List.map, DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, Rat.cast_one, zero_add]
    rw [value, ho, hi, hj, hw]
    have real := mirror_edges M root edge back
    linarith only [real]

/-- These are the three area arguments used by the 125 charts. The two
star rules demand incidence in the very same remaining set of faces. -/
inductive OriginalRegion (E : Finset (((Classification.MinimumStress.original M).val).Face)) (rate : ℚ) : Prop where
  | ordinary (amount : (E.card : ℚ) * triCap ≤ rate)
  | four (u : Fin (((Classification.MinimumStress.original M).val).m)) (hi : u ∈ (((Classification.MinimumStress.original M).val).interiorSites))
      (same : E = DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) u) (degree : (neighbors (((Classification.MinimumStress.original M).val).center) u).card = 4) (amount : 4 ≤ rate)
  | five (u : Fin (((Classification.MinimumStress.original M).val).m)) (hi : u ∈ (((Classification.MinimumStress.original M).val).interiorSites))
      (includes : DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) u ⊆ E) (degree : (neighbors (((Classification.MinimumStress.original M).val).center) u).card = 5)
      (amount : (E.card : ℚ) * triCap - 27/100 ≤ rate)

variable {M} in
theorem OriginalRegion.bound {E rate} (rule : OriginalRegion M E rate) :
    (∑ f ∈ E, B15.PositiveCells.OriginalRows.originalArea M f) ≤ (rate : ℝ) * (optimalRadius M.count)^2 := by
  cases rule with
  | ordinary amount =>
    exact (region_cap M E).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast amount) (sq_nonneg _))
  | four u hi eq deg amount =>
    rw [eq]
    exact (four_limit M u hi deg).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast amount) (sq_nonneg _))
  | five u hi includes degree amount =>
    have h := region M hi degree.le E includes
    rw [ite_eq_right (by omega : (neighbors (((Classification.MinimumStress.original M).val).center) u).card ≠ 4)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by have ha := (Rat.cast_le (K := ℝ)).mpr amount; push_cast at ha; exact ha) (sq_nonneg _))

variable {w : Leg ((Classification.MinimumStress.original M).val) → ℝ} {C : MinimumCell M w} {h : C.band = .six} {P f g}
variable {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B) = 16)

structure OriginalChart (c : Chart) where
  points : Site → Point
  word : c.word = DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev
  collar : ∀ u : Site, u.val < 70 → points u = DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M R K hb u
  rods : ∀ r ∈ c.extraRods, OriginalRod M points rev r
  faces : ∀ b ∈ c.faceBills, ∃ L : RealFaces M points rev b.faces,
    if b.complement then L.selected ⊆ Finset.univ \ collarSet R ∧
      OriginalRegion M ((Finset.univ \ collarSet R) \ L.selected) b.rate
    else OriginalRegion M L.selected b.rate

theorem no_original_chart (hn : M.diagram.m = 30) (hB : M.diagram.B = 16)
    (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (two : C.inside = 2) (hk : R.K = 11)
    (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0) (loads : ∀ u : RunPort R, u.1 ≠ R.mark → loadedPort M R u)
    (i : Fin 125) (L : OriginalChart M R K hb (chartAt i.val)) : False := by
  apply impossible M R K hb hn hB S A two fill loads i L.points L.word L.collar
  intro b mem
  rcases List.mem_append.mp mem with leg | face
  · obtain ⟨r, found, rfl⟩ := List.mem_map.mp leg
    exact (L.rods r found).paid
  · obtain ⟨q, found, rfl⟩ := List.mem_map.mp face
    obtain ⟨N, rule⟩ := L.faces q found
    rcases q with ⟨complement, ts, rate⟩
    cases complement with
    | true =>
      change N.selected ⊆ Finset.univ \ collarSet R ∧
        OriginalRegion M ((Finset.univ \ collarSet R) \ N.selected) rate at rule
      exact complement_paid M R K hb N hk (M.trace_initial.symm ▸ hn) L.collar
        rule.1 rate rule.2.bound
    | false =>
      change OriginalRegion M N.selected rate at rule
      simp only [Fits, FaceBill.charge, DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, zero_add]
      rw [N.value]
      linarith only [rule.bound]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide
open scoped BigOperators
noncomputable section

def straight {m : ℕ} [NeZero m] (i : Fin m) : Finset (Fin m) := {i,i+1,i+2}
def bent {m : ℕ} [NeZero m] (i : Fin m) (b : Bool) : Finset (Fin m) := {i,if b then i+1 else i+2,i+3}
def sides {m : ℕ} [NeZero m] (U : Finset (Fin m)) := Finset.univ.filter (fun i : Fin m=>i∈U ∧ i+1∈U)
def short {m : ℕ} (i j : Fin m) : Prop := (i-j).val≤3 ∨ (j-i).val≤3

private theorem all_10 : ((Finset.univ : Finset (Fin 10)).powersetCard 3).checkAll (fun A=>decide
    ((∀ i∈A, ∀ j∈A, (i-j).val≤3 ∨ (j-i).val≤3) →
    (∃ i,A=straight i ∧ (sides A).card=2) ∨ (∃ i b,A=bent i b ∧ (sides A).card=1))) = true := by
  native_decide

private theorem all_11 : ((Finset.univ : Finset (Fin 11)).powersetCard 3).checkAll (fun A=>decide
    ((∀ i∈A, ∀ j∈A, (i-j).val≤3 ∨ (j-i).val≤3) →
    (∃ i,A=straight i ∧ (sides A).card=2) ∨ (∃ i b,A=bent i b ∧ (sides A).card=1))) = true := by
  native_decide

private theorem all_12 : ((Finset.univ : Finset (Fin 12)).powersetCard 3).checkAll (fun A=>decide
    ((∀ i∈A, ∀ j∈A, (i-j).val≤3 ∨ (j-i).val≤3) →
    (∃ i,A=straight i ∧ (sides A).card=2) ∨ (∃ i b,A=bent i b ∧ (sides A).card=1))) = true := by
  native_decide

variable {m : ℕ} [instM : NeZero m]

private theorem local_shapes (sz : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m) (U : Finset (Fin m)) (card : U.card=3) (near : ∀ i∈U,∀ j∈U,short i j) :
    (∃ i, U=straight i ∧ (sides U).card=2) ∨ (∃ i b,U=bent i b ∧ (sides U).card=1) := by
  rcases sz with rfl|rfl|rfl
  · rw [show instM = (inferInstance : NeZero 10) from rfl]
    exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp all_10 U (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,card⟩)) near
  · rw [show instM = (inferInstance : NeZero 11) from rfl]
    exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp all_11 U (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,card⟩)) near
  · rw [show instM = (inferInstance : NeZero 12) from rfl]
    exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp all_12 U (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,card⟩)) near

variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=m)

def footprint (f : M.diagram.Face) := Finset.univ.filter (fun i : Fin m=>Separator.SmallSide.site M P hk i∈f.val)
def oneSide := (shellTriangles M.diagram).filter fun f=>(sides (footprint (m := m) M P hk f)).card=1

theorem close (sz : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m) (C : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Measured M P) {i j : Fin m}
    (edge : VoronoiAdjacent M.diagram.center (Separator.SmallSide.site M P hk i) (Separator.SmallSide.site M P hk j)) : short i j := by
  let v := Separator.SmallSide.site M P hk
  have shortSide {a b : Fin m} (edge' : VoronoiAdjacent M.diagram.center (v a) (v b))
      (le : 2*(b-a).val≤m) : (b-a).val≤3 := by
    by_contra! far
    have actual : VoronoiAdjacent M.diagram.center (vertex M P hk a 0) (vertex M P hk a (b-a)) := by
      change VoronoiAdjacent M.diagram.center (v (a+0)) (v (a+(b-a)))
      rw [add_zero,show a+(b-a)=b by abel];exact edge'
    obtain ⟨⟨_,H⟩,_⟩ := C hk a (b-a) (by omega) (by omega) actual
    exact (not_le_of_gt far H.short).elim
  rcases (show ∀ a b:Fin m,2*(a-b).val≤m ∨ 2*(b-a).val≤m by rcases sz with rfl|rfl|rfl <;> decide) i j with f|f
  · exact Or.inl (shortSide edge.symm f)
  · exact Or.inr (shortSide edge f)

omit [NeZero m] in
include T in
theorem image_eq (f : M.diagram.Face) (hf : f∈shellTriangles M.diagram) :
    (footprint (m := m) M P hk f).image (Separator.SmallSide.site M P hk)=f.val := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hi).2
  · intro h
    have inside := (Finset.mem_filter.mp hf).2 h
    have central : z∈originalBlock M.root := T.full.symm ▸ (Finset.mem_filter.mp inside).1
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp (P.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨central,inside⟩)
    have back : (i.cast hk).cast hk.symm=i := Fin.ext rfl
    have hit : Separator.SmallSide.site M P hk (i.cast hk)=z := by simpa only [Separator.SmallSide.site,back] using e
    exact Finset.mem_image.mpr ⟨i.cast hk,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit.symm ▸ h⟩,hit⟩

include T in
/-- The index footprint of every physical SSS face is one of the local triangles
inside a path of at most three original shell edges. -/
theorem shapes (hm : M.diagram.m=30) (hb : M.diagram.B=16) (f : M.diagram.Face) (hf : f∈shellTriangles M.diagram) :
    let V := footprint (m := m) M P hk f
    (∃ i,V=straight i ∧ (sides V).card=2) ∨ (∃ i b,V=bent i b ∧ (sides V).card=1) := by
  let v := Separator.SmallSide.site M P hk
  have inj : Function.Injective v := fun i j e=>Fin.ext (by simpa using congrArg (Fin.val : Fin P.size → ℕ) (P.vertex.injective e))
  have card := congrArg Finset.card (image_eq M P T hk f hf)
  rw [Finset.card_image_of_injective _ inj,f.card] at card
  have sz : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m := by have h:=T.sizes;unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes;omega
  apply local_shapes sz _ card
  intro i hi j hj
  by_cases eq : i=j
  · rw [eq];left;simp
  · exact close M P hk sz (DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.measured M P T hm hb) (Classification.NineShellEars.face_adjacent M.diagram f
      (inj.ne eq) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)

include T in
/-- Bound the number of individual rim edges used by all shell triangles.
A rim edge has only one physical incident triangle inside the original core. -/
theorem cap_budget (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    2*(shellTriangles M.diagram).card≤m+(oneSide M P hk).card := by
  classical
  have sz : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m := by have h:=T.sizes;unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes;omega
  let E := shellTriangles M.diagram
  let W := fun f : M.diagram.Face=>sides (footprint (m := m) M P hk f)
  let v := Separator.SmallSide.site M P hk
  have step (i : Fin m) : finRotate P.size (i.cast hk.symm)=(i+1).cast hk.symm := by
    apply Fin.ext
    rcases sz with rfl|rfl|rfl <;> simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,Fin.val_add,Fin.val_one,hk]
  have asFace {i : Fin m} {f : M.diagram.Face} (hf : f∈E) (hi : i∈W f) :
      f∈pairFaces M.diagram.center (originalBlock M.root) (v i) (v (i+1)) := by
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp hi).2
    have inside : f.val⊆originalBlock M.root := by
      rw [T.full]
      exact ((Finset.mem_filter.mp hf).2).trans (fun _ h=>(Finset.mem_filter.mp h).1)
    exact mem_pairFaces.mpr ⟨inside,(Finset.mem_filter.mp a).2,(Finset.mem_filter.mp b).2⟩
  have dis : ∀ f∈E,∀ g∈E,f≠g → Disjoint (W f) (W g) := by
    classical
    intro f hf g hg ne
    apply Finset.disjoint_left.mpr
    intro i fi gi
    have card := pair_card_one_of_rim M.diagram.normalizedCover (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem P (i.cast hk.symm))
    rw [step] at card
    exact ne (Finset.card_le_one.mp card.le f (asFace hf fi) g (asFace hg gi))
  have sum : (∑ f∈E,(W f).card)≤m := by
    rw [←Finset.card_biUnion (fun f hf g hg neq=>dis f hf g hg neq)]
    simpa only [Fintype.card_fin] using Finset.card_le_univ (E.biUnion W)
  have paid : (∑ f∈E,((W f).card+if (W f).card=1 then 1 else 0))=∑ _f∈E,2 := by
    apply Finset.sum_congr rfl
    intro f hf
    rcases shapes M P T hk hm hb f hf with ⟨i,_,count⟩|⟨i,b,_,count⟩ <;> change (W f).card=_ at count <;> simp [count]
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,←Finset.card_filter] at paid
  change 2*E.card≤m+(E.filter (fun f=>(W f).card=1)).card
  omega

include T in
theorem mark (hm : M.diagram.m=30) (hb : M.diagram.B=16) (f : M.diagram.Face) (used : f∈oneSide M P hk) :
    ∃ i b,footprint (m := m) M P hk f=bent i b ∧ DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Faces M P hk i 3 := by
  have sz : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m := by have h:=T.sizes;unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes;omega
  obtain ⟨hf,one⟩ := Finset.mem_filter.mp used
  rcases shapes M P T hk hm hb f hf with ⟨_,_,two⟩|⟨i,b,labels,_⟩
  · omega
  · refine ⟨i,b,labels,?_⟩
    let v := Separator.SmallSide.site M P hk
    have start : i∈footprint (m := m) M P hk f := by rw [labels];simp [bent]
    have finish : i+3∈footprint (m := m) M P hk f := by rw [labels];simp [bent]
    have inj : Function.Injective v := fun j l e=>Fin.ext (by simpa using congrArg (Fin.val : Fin P.size → ℕ) (P.vertex.injective e))
    have adj := Classification.NineShellEars.face_adjacent M.diagram f (inj.ne (by
      intro h; have hv := congrArg Fin.val h; rw [Fin.val_add, show (3 : Fin m).val = 3 % m from rfl] at hv
      rcases sz with rfl|rfl|rfl <;> omega))
      (Finset.mem_filter.mp start).2 (Finset.mem_filter.mp finish).2
    apply (DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.measured M P T hm hb hk i 3
      (by rw [show (3 : Fin m).val = 3 % m from rfl]; rcases sz with rfl|rfl|rfl <;> omega)
      (by rw [show (3 : Fin m).val = 3 % m from rfl]; rcases sz with rfl|rfl|rfl <;> omega) ?_).2
    change VoronoiAdjacent M.diagram.center (v (i+0)) (v (i+3))
    simpa only [add_zero] using adj

include T in
/-- Seven shell triangles require at least two physical nonconsecutive shell
triangles. Each is part of a genuine two-face quadrilateral. -/
theorem seven (hk : P.size=12) (hm : M.diagram.m=30) (hb : M.diagram.B=16) (caps : (shellTriangles M.diagram).card=7) :
    2≤(oneSide (m := 12) M P hk).card ∧ ∀ f∈oneSide (m := 12) M P hk, ∃ i b, footprint (m := 12) M P hk f=bent i b ∧
      DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Faces M P hk i 3 := by
  have budget := cap_budget (m := 12) M P T hk hm hb
  refine ⟨by omega,?_⟩
  exact mark (m := 12) M P T hk hm hb

theorem opposite_diagonals (sz : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m) (C : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Measured M P) (i : Fin m) {f g : M.diagram.Face}
    (h₁ : footprint (m := m) M P hk f=bent i true) (h₂ : footprint (m := m) M P hk g=bent i false) : False := by
  classical
  let v := vertex M P hk i
  have get {j : Fin m} {t : M.diagram.Face} (h : i+j∈footprint (m := m) M P hk t) : v j∈t.val :=
    (Finset.mem_filter.mp h).2
  have a : v 1∈f.val := get (by rw [h₁];simp [bent])
  have b : v 3∈f.val := get (by rw [h₁];simp [bent])
  have x : v 0∈g.val := get (by rw [h₂];simp [bent])
  have y : v 2∈g.val := get (by rw [h₂];simp [bent])
  have inj := vertex_inj M P hk i
  have xy := Classification.NineShellEars.face_adjacent M.diagram g (inj.ne (by
    intro h; have hv := congrArg Fin.val h; rw [show (0 : Fin m).val = 0 % m from rfl, show (2 : Fin m).val = 2 % m from rfl] at hv; rcases sz with rfl|rfl|rfl <;> omega)) x y
  have ab := Classification.NineShellEars.face_adjacent M.diagram f (inj.ne (by
    intro h; have hv := congrArg Fin.val h; rw [show (1 : Fin m).val = 1 % m from rfl, show (3 : Fin m).val = 3 % m from rfl] at hv; rcases sz with rfl|rfl|rfl <;> omega)) a b
  obtain ⟨⟨W,H⟩,_⟩ := C hk i 2
    (by rw [show (2 : Fin m).val = 2 % m from rfl]; rcases sz with rfl|rfl|rfl <;> omega)
    (by rw [show (2 : Fin m).val = 2 % m from rfl]; rcases sz with rfl|rfl|rfl <;> omega) xy
  have within := (H.inside 1).mpr (by simp only [middle, Finset.mem_filter, Finset.mem_univ, true_and]; rw [show (1 : Fin m).val = 1 % m from rfl, show (2 : Fin m).val = 2 % m from rfl]; rcases sz with rfl|rfl|rfl <;> omega)
  have off : v 3∉W.base.val := by
    dsimp only [v]
    rw [H.base]
    change vertex M P hk i 3 ∉ ({vertex M P hk i 0, vertex M P hk i 2} : Finset _)
    simp only [Finset.mem_insert, Finset.mem_singleton, inj.eq_iff]
    intro h
    rcases h with h | h <;> have hv := congrArg Fin.val h
    · rw [show (3 : Fin m).val = 3 % m from rfl, show (0 : Fin m).val = 0 % m from rfl] at hv; rcases sz with rfl|rfl|rfl <;> omega
    · rw [show (3 : Fin m).val = 3 % m from rfl, show (2 : Fin m).val = 2 % m from rfl] at hv; rcases sz with rfl|rfl|rfl <;> omega
  have beyond := neighbor_inside W within (Finset.mem_filter.mp (site_mem M P hk (i+3))).1 off ab
  exact (by simp only [middle, Finset.mem_filter, Finset.mem_univ, true_and]; rw [show (3 : Fin m).val = 3 % m from rfl, show (2 : Fin m).val = 2 % m from rfl]; rcases sz with rfl|rfl|rfl <;> omega : (3:Fin m)∉middle (2:Fin m)) ((H.inside 3).mp beyond)

include T in
/-- Distinct single-rim-side SSS triangles give distinct three-step bases.
The opposite triangulations of a four-shell cap would cross the two-step
chord at its unique enclosed original shell vertex. -/
theorem two_quads (hk : P.size=12) (hm : M.diagram.m=30) (hb : M.diagram.B=16) (caps : (shellTriangles M.diagram).card=7) :
    ∃ i j : Fin 12, i≠j ∧ DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Faces M P hk i 3 ∧ DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Faces M P hk j 3 := by
  obtain ⟨count,marks⟩ := seven M P T hk hm hb caps
  obtain ⟨f,hf,g,hg,fg⟩ := Finset.one_lt_card.mp (show 1<(oneSide (m := 12) M P hk).card by omega)
  obtain ⟨i,b,labels,quad⟩ := marks f hf
  obtain ⟨j,c,labels',quad'⟩ := marks g hg
  refine ⟨i,j,?_,quad,quad'⟩
  rintro rfl
  have original : footprint (m := 12) M P hk f≠footprint (m := 12) M P hk g := by
    intro e
    apply fg
    apply Subtype.ext
    rw [←image_eq (m := 12) M P T hk f (Finset.mem_filter.mp hf).1,
      ←image_eq (m := 12) M P T hk g (Finset.mem_filter.mp hg).1,e]
  have C : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Measured M P := DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.measured M P T hm hb
  cases b <;> cases c
  · exact original (labels.trans labels'.symm)
  · exact opposite_diagonals (m := 12) M P hk (Or.inr (Or.inr rfl)) C i labels' labels
  · exact opposite_diagonals (m := 12) M P hk (Or.inr (Or.inr rfl)) C i labels labels'
  · exact original (labels.trans labels'.symm)

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps
end
