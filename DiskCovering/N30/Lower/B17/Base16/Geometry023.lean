module

public import DiskCovering.N30.Lower.B15.PositiveCells.StarLimit
public import DiskCovering.N30.Lower.B16.Leaf.Area
public import DiskCovering.N30.Lower.B16.SingleCap.Rows
public import DiskCovering.N30.Lower.B17.Base16.Geometry016
public import DiskCovering.N30.Lower.B17.Base16.Geometry020
public import DiskCovering.N30.Lower.B17.Base16.Geometry022
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch
open DiskCovering.Geometry.Basic (length sqNorm)
open DiskCovering.N30.Lower.B16.Individual DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
open Energy.Schur.Exact.HermitianSchur Energy.Schur.SharedSchurKernel

/-- A single witness with three integer prices on its three original legs. -/
structure Triangle where
  a : ℕ
  b : ℕ
  c : ℕ
  u : ℕ
  v : ℕ
  w : ℕ

structure Price where
  ring : Row
  faces : List Triangle

structure Leg where
  face : Fin 16
  vertex : ℕ
  weight : ℕ

def Triangle.legs (f : Triangle) (j : ℕ) : List Leg :=
  let i : Fin 16 := ⟨j%16,Nat.mod_lt _ (by decide)⟩
  [⟨i,f.a,f.u⟩,⟨i,f.b,f.v⟩,⟨i,f.c,f.w⟩]

def Price.legs (p : Price) : List Leg := p.faces.zipIdx.flatMap fun (f,j) => f.legs j

def deepSlot (k v : ℕ) : Fin 4 := ⟨(v-k)%4,Nat.mod_lt _ (by decide)⟩

def vertexSlot (k v : ℕ) : Fin 76 :=
  if v<k then Fin.castAdd 20 (shell k v) else Fin.natAdd 56 ((deepSlot k v).castAdd 16)

def witnessSlot (j : Fin 16) : Fin 76 := Fin.natAdd 56 (Fin.natAdd 4 j)

def legTerms (k : ℕ) (ls : List Leg) : Terms 76 := ls.map fun l =>
  (8*(l.weight:ℚ),.rod (witnessSlot l.face) (vertexSlot k l.vertex))

def Price.terms (p : Price) : Terms 76 :=
  relabel (Fin.castAdd 20) (systemTerms p.ring.system) ++ legTerms p.ring.k p.legs

def Price.budget (p : Price) : ℚ := max 0 p.ring.budget + ((p.legs.map Leg.weight).sum:ℕ)

structure Bounds (p : Price) : Prop where
  small : p.ring.k ≤ 12
  digits : (DiskCovering.N30.Lower.B16.Individual.digits p.ring.k p.ring.code).sum=16
  faces : p.faces.length≤16
  labels : p.faces.all (fun f => decide (f.a<f.b ∧ f.b<f.c ∧ f.c<14))=true
  lengths : p.ring.rodPrices.length=48+3*p.ring.k
  prices : (p.ring.rodPrices.drop 32).all (fun x => decide (0≤x)) = true
  pins : p.ring.diagonals.length = 16
  margin : radiusCap^2*p.budget + p.ring.diagBudget < (den:ℚ)*jointFloor

instance (p : Price) : Decidable (Bounds p) :=
  decidable_of_iff (p.ring.k ≤ 12 ∧
      (DiskCovering.N30.Lower.B16.Individual.digits p.ring.k p.ring.code).sum=16 ∧
      p.faces.length≤16 ∧
      p.faces.all (fun f => decide (f.a<f.b ∧ f.b<f.c ∧ f.c<14))=true ∧
      p.ring.rodPrices.length=48+3*p.ring.k ∧
      (p.ring.rodPrices.drop 32).all (fun x => decide (0≤x)) = true ∧
      p.ring.diagonals.length = 16 ∧
      radiusCap^2*p.budget + p.ring.diagBudget < (den:ℚ)*jointFloor)
    ⟨fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, fun h => ⟨h.small, h.digits, h.faces, h.labels, h.lengths, h.prices, h.pins, h.margin⟩⟩

structure Conditions (p : Price) : Prop extends Bounds p where
  free : p.ring.debit=0

instance (p : Price) : Decidable (Conditions p) :=
  decidable_of_iff (Bounds p ∧ p.ring.debit=0) ⟨fun ⟨h,z⟩=>⟨h,z⟩,fun h=>⟨h.toBounds,h.free⟩⟩

@[no_expose] def checkedBudget (p:Price) : Bool :=
  decide (Bounds p) && Energy.Schur.Exact.HermitianSchur.check (relabel Fin.rev p.terms)

@[no_expose] def check (p : Price) : Bool :=
  decide (Conditions p) && Energy.Schur.Exact.HermitianSchur.check (relabel Fin.rev p.terms)

theorem budget_of_check {p:Price} (h:check p=true) : checkedBudget p=true := by
  obtain ⟨v,w⟩:=Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (of_decide_eq_true v : Conditions p).toBounds,w⟩

theorem budgetBounds {p:Price} (ok:checkedBudget p=true) : Bounds p := by
  unfold checkedBudget at ok
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

theorem conditions {p : Price} (ok : check p=true) : Conditions p := by
  unfold check at ok
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

def readTriangle : StateT DiskCovering.Exact.Certificate.CompactStream.Cursor Option Triangle := do
  let a ← DiskCovering.Exact.Certificate.CompactStream.readNat
  let b ← DiskCovering.Exact.Certificate.CompactStream.readNat
  let c ← DiskCovering.Exact.Certificate.CompactStream.readNat
  let u ← DiskCovering.Exact.Certificate.CompactStream.readNat
  let v ← DiskCovering.Exact.Certificate.CompactStream.readNat
  let w ← DiskCovering.Exact.Certificate.CompactStream.readNat
  return ⟨a,b,c,u,v,w⟩

def read : StateT DiskCovering.Exact.Certificate.CompactStream.Cursor Option Price := do
  let ring ← readRowCS
  let faces ← DiskCovering.Exact.Certificate.CompactStream.readList readTriangle
  return ⟨ring,faces⟩

def unpack (payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) : List Price :=
  (DiskCovering.N30.Lower.B17.Base16.OriginalText.parseChunked payload (DiskCovering.Exact.Certificate.CompactStream.readList read)).getD []

def readScaledTriangle (scale : ℕ) : StateT DiskCovering.Exact.Certificate.CompactStream.Cursor Option Triangle := do
  let a ← DiskCovering.Exact.Certificate.CompactStream.readNat
  let b ← DiskCovering.Exact.Certificate.CompactStream.readNat
  let c ← DiskCovering.Exact.Certificate.CompactStream.readNat
  let u ← DiskCovering.Exact.Certificate.CompactStream.readNat
  let v ← DiskCovering.Exact.Certificate.CompactStream.readNat
  let w ← DiskCovering.Exact.Certificate.CompactStream.readNat
  return ⟨a,b,c,u*scale,v*scale,w*scale⟩

def readScaled : StateT DiskCovering.Exact.Certificate.CompactStream.Cursor Option Price := do
  let scale ← DiskCovering.Exact.Certificate.CompactStream.readNat
  DiskCovering.N30.Lower.B16.Individual.requireCS (decide (0 < scale))
  let ring ← readRowCS
  let sc : Int := (scale : Int)
  let ring' : Row :=
    { ring with
      repair := ring.repair * scale
      rodPrices := ring.rodPrices.map (· * sc)
      diagonals := ring.diagonals.map (· * sc) }
  let faces ← DiskCovering.Exact.Certificate.CompactStream.readList (readScaledTriangle scale)
  return ⟨ring',faces⟩

def unpackScaled (payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) : List Price :=
  (DiskCovering.N30.Lower.B17.Base16.OriginalText.parseChunked payload (DiskCovering.Exact.Certificate.CompactStream.readList readScaled)).getD []

noncomputable section
theorem extra_bound (k : ℕ) (y : Fin 76 → Point) (t : ℝ) (ls : List Leg)
    (rods : ∀ l∈ls, sqDist (y (witnessSlot l.face)) (y (vertexSlot k l.vertex))≤t) :
    eval y (legTerms k ls) ≤ 8*((ls.map Leg.weight).sum:ℝ)*t := by
  induction ls with
  | nil => simp [legTerms,eval]
  | cons l ls ih =>
    have single := mul_le_mul_of_nonneg_left (rods l (by simp)) (by positivity : (0:ℝ)≤8*l.weight)
    have tail := ih (fun m hm => rods m (List.mem_cons_of_mem _ hm))
    change ((8*(l.weight:ℚ):ℚ):ℝ)*sqDist _ _ + eval y (legTerms k ls) ≤ _
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
    linarith only [single,tail]

/-- All terms of the positional certificate use one copy of each deep vertex
and one position for each named triangle witness. -/
theorem excluded_of_shape (p : Price) (ok : checkedBudget p=true) (z : Site→Point) (y : Fin 76→Point) (s : ℝ)
    (initial : y ∘ Fin.castAdd 20 = z) (hs : s^2≤(radiusCap:ℝ)^2)
    (base:shapeEnergy p.ring z≤8*((radiusCap:ℝ)^2*max 0 (p.ring.budget:ℝ)))
    (unit : ∀ i : Fin 16, sqNorm (z (site i.val))=1) (floor : (jointFloor:ℝ)≤jointEnergy z)
    (legs : ∀ l∈p.legs, sqDist (y (witnessSlot l.face)) (y (vertexSlot p.ring.k l.vertex))≤s^2) : False := by
  have h : Bounds p := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have pins := unit_anchor_of_length p.ring h.pins z unit
  have margin : (radiusCap:ℝ)^2*(max 0 (p.ring.budget:ℝ)+((p.legs.map Leg.weight).sum:ℕ))+
      (p.ring.diagBudget:ℝ)<(den:ℝ)*(jointFloor:ℝ) := by
    have strict := (Rat.cast_lt (K:=ℝ)).mpr h.margin
    simp only [Price.budget,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_max,Rat.cast_zero,
      Rat.cast_natCast,Rat.cast_intCast] at strict
    exact strict
  unfold checkedBudget at ok
  have pos := Energy.Schur.Exact.HermitianSchur.check_sound _ (Bool.and_eq_true_iff.mp ok).2 (y ∘ Fin.rev)
  have cancel : (y ∘ Fin.rev) ∘ Fin.rev=y := by funext i; simp [Function.comp_def]
  rw [eval_relabel,cancel,Price.terms,eval_append,eval_relabel,initial,eval_system] at pos
  have extra := extra_bound p.ring.k y ((radiusCap:ℝ)^2) p.legs (fun l hl => (legs l hl).trans hs)
  have balance : 8*(den:ℝ)*jointEnergy z ≤ shapeEnergy p.ring z + anchorBill p.ring z +
      eval y (legTerms p.ring.k p.legs) := by
    simp only [DiskCovering.N30.Lower.B16.Individual.Row.system,List.map_append,List.sum_append] at pos
    unfold shapeEnergy anchorBill jointEnergy lengthEnergy atomEnergy
    norm_num [den] at pos ⊢
    linarith only [pos]
  rw [pins] at balance
  norm_num only [den,Int.cast_ofNat] at balance margin
  linarith only [margin,balance,base,extra,floor]

theorem excluded_of_budget (p : Price) (ok : checkedBudget p=true) (z : Site→Point) (y : Fin 76→Point) (s : ℝ)
    (initial : y ∘ Fin.castAdd 20 = z) (hs : s^2≤(radiusCap:ℝ)^2) (rods : Contacts z s p.ring.k p.ring.code)
    (outer : cycleFlux 16 owner z≤2*s^2*42*(triangleCap:ℝ))
    (core : cycleFlux p.ring.k (shell p.ring.k) z ≤
      2*s^2*((26-(p.ring.k:ℝ))*(triangleCap:ℝ)-(p.ring.debit:ℝ)/1000))
    (unit : ∀ i : Fin 16, sqNorm (z (site i.val))=1) (floor : (jointFloor:ℝ)≤jointEnergy z)
    (legs : ∀ l∈p.legs, sqDist (y (witnessSlot l.face)) (y (vertexSlot p.ring.k l.vertex))≤s^2) : False := by
  have h : Bounds p := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  exact excluded_of_shape p ok z y s initial hs (shape_bound_of_bill p.ring z s hs
    (rod_bill_of_prices p.ring h.lengths h.prices z rods) outer core) unit floor legs

theorem excluded_of_split (p : Price) (ok : checkedBudget p=true) (z : Site→Point) (y : Fin 76→Point) (s : ℝ)
    (initial : y ∘ Fin.castAdd 20 = z) (hs : s^2≤(radiusCap:ℝ)^2)
    (rods:Contacts z s p.ring.k p.ring.code) (o d:ℕ)
    (rate:p.ring.debit*p.ring.corePrice≤o*p.ring.ownerPrice+d*p.ring.corePrice)
    (outer:cycleFlux 16 owner z≤2*s^2*(42*(triangleCap:ℝ)-(o:ℝ)/1000))
    (core:cycleFlux p.ring.k (shell p.ring.k) z≤2*s^2*((26-(p.ring.k:ℝ))*(triangleCap:ℝ)-(d:ℝ)/1000))
    (unit : ∀ i : Fin 16, sqNorm (z (site i.val))=1) (floor : (jointFloor:ℝ)≤jointEnergy z)
    (legs : ∀ l∈p.legs, sqDist (y (witnessSlot l.face)) (y (vertexSlot p.ring.k l.vertex))≤s^2) : False := by
  have h : Bounds p := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  exact excluded_of_shape p ok z y s initial hs (split_shape p.ring z s o d rate hs
    (rod_bill_of_prices p.ring h.lengths h.prices z rods) outer core) unit floor legs

end
theorem excluded (p : Price) (ok : check p=true) (z : Site→Point) (y : Fin 76→Point) (s : ℝ)
    (initial : y ∘ Fin.castAdd 20 = z) (hs : s^2≤(radiusCap:ℝ)^2) (rods : Contacts z s p.ring.k p.ring.code)
    (outer : cycleFlux 16 owner z≤2*s^2*42*(triangleCap:ℝ))
    (core : cycleFlux p.ring.k (shell p.ring.k) z ≤
      2*s^2*((26-(p.ring.k:ℝ))*(triangleCap:ℝ)-(p.ring.debit:ℝ)/1000))
    (unit : ∀ i : Fin 16, sqNorm (z (site i.val))=1) (floor : (jointFloor:ℝ)≤jointEnergy z)
    (legs : ∀ l∈p.legs, sqDist (y (witnessSlot l.face)) (y (vertexSlot p.ring.k l.vertex))≤s^2) : False :=
  excluded_of_budget p (budget_of_check ok) z y s initial hs rods outer core unit floor legs

end DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement
open DiskCovering.N30.Lower.B16.Individual (Header entry index_of_header originalHeaders triangleCap)
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.LimitDiagram
open B15.PositiveCells DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.TwoFiveStars DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.FaceStressModel DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells
open Filter
open scoped Topology BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "r₀" => optimalRadius M.count

private theorem sample {n : ℕ} (D : Diagram n radius) (F : Finset D.val.Face)
    (T : Finset (Triple n)) (tags : T=F.image (labels D)) {c : ℕ}
    (paid : (c:ℝ)/1000≤∑f∈F,tax D.val.rho f) :
    (∑ t∈T,B15.PositiveCells.StarSamples.value (Classification.LimitDiagram.points D) t)≤
      ((T.card:ℝ)*(triangleCap:ℝ)-(c:ℝ)/1000)*D.val.rho^2 := by
  have card : T.card=F.card := by rw [tags,Finset.card_image_of_injective _ (B15.PositiveCells.StarSamples.injective D)]
  have value : (∑t∈T,B15.PositiveCells.StarSamples.value (Classification.LimitDiagram.points D) t)=(∑ f∈F,area f D.val.rho)*D.val.rho^2 := by
    rw [tags,Finset.sum_image (B15.PositiveCells.StarSamples.injective D).injOn,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun f _=>B15.PositiveCells.StarSamples.sample_value D f)
  simp only [tax,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at paid
  have cap:=mul_le_mul_of_nonneg_left DiskCovering.N30.Lower.B16.Individual.StarPayments.triangle_upper (Nat.cast_nonneg F.card:0≤(F.card:ℝ))
  rw [value,card]
  exact mul_le_mul_of_nonneg_right (by linarith only [paid,cap]) (sq_nonneg _)

private theorem transfer (F : Finset ((original M).val).Face) (T : Finset (Triple M.count))
    (tags : T=F.image (labels (original M))) (c : ℕ)
    (every : ∀ k,(∑t∈T,B15.PositiveCells.StarSamples.value (Classification.LimitDiagram.points (M.trace k)) t)≤
      ((T.card:ℝ)*(triangleCap:ℝ)-(c:ℝ)/1000)*(M.trace k).val.rho^2) :
    r₀^2*((c:ℝ)/1000)≤∑ f∈F,((triangleCap:ℝ)*r₀^2-B15.PositiveCells.OriginalRows.originalArea M f) := by
  have cont : Continuous (fun p : Slot M.count→Point=>∑t∈T,B15.PositiveCells.StarSamples.value p t) := by
    fun_prop [B15.PositiveCells.StarSamples.value,sites,orient,cross,vsub]
  have paid:=le_of_tendsto_of_tendsto' ((cont.tendsto _).comp M.trace_points)
    (tendsto_const_nhds.mul (M.trace_minimum.pow 2)) every
  have amount (f : ((original M).val).Face) : B15.PositiveCells.StarSamples.value M.positions (labels (original M) f)=B15.PositiveCells.OriginalRows.originalArea M f := by
    simp only [B15.PositiveCells.StarSamples.value,labels,B15.PositiveCells.OriginalRows.originalArea,originalCenter,←M.trace_sites]
  change (∑t∈T,B15.PositiveCells.StarSamples.value M.positions t)≤((T.card:ℝ)*(triangleCap:ℝ)-(c:ℝ)/1000)*r₀^2 at paid
  rw [tags,Finset.card_image_of_injective _ (B15.PositiveCells.StarSamples.injective _),Finset.sum_image (B15.PositiveCells.StarSamples.injective _).injOn] at paid
  simp only [amount] at paid
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  linarith only [paid]

def label (z : Fin ((original M).val).m) := Fin.cast (original M).property z

def atSample (k : ℕ) (z : Fin ((original M).val).m) := Fin.cast (M.trace k).property.symm (label M z)

private theorem sameStar (k : ℕ) (z : Fin ((original M).val).m) :
    B15.PositiveCells.StarSamples.tagged (shape (original M)) (label M z) =
      (DiskCovering.N30.Lower.B16.StarFaceGeometry.star (M.trace k).val.center (atSample M k z)).image (labels (M.trace k)) := by
  rw [←M.frozen k]
  simpa [atSample] using B15.PositiveCells.StarSamples.original_set (M.trace k) (atSample M k z)

private theorem sameInside (k : ℕ) (z : Fin ((original M).val).m) (inside : z∉unitBoundaryCells ((original M).val).center) :
    atSample M k z∉unitBoundaryCells (M.trace k).val.center := by
  have free : ¬∃ i b,(shape (original M)).2 i=some (label M z,b) := by
    intro h
    exact inside (by simpa [label] using (B15.PositiveCells.StarSamples.owner_code (original M) (label M z)).mp h)
  intro owned
  obtain ⟨i,b,e⟩:=(B15.PositiveCells.StarSamples.owner_code (M.trace k) (label M z)).mpr owned
  exact free ⟨i,b,by simpa only [M.frozen k] using e⟩

private theorem sameDegree (k : ℕ) (z : Fin ((original M).val).m) (inside : z∉unitBoundaryCells ((original M).val).center) :
    DiskCovering.N30.Lower.B16.Individual.StarPayments.degree (M.trace k).val (atSample M k z)=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) z := by
  rw [DiskCovering.N30.Lower.B16.Individual.StarPayments.degree,DiskCovering.N30.Lower.B16.Individual.StarPayments.degree,←star_card (M.trace k).val.normalizedCover (sameInside M k z inside),
    ←star_card ((original M).val).normalizedCover inside]
  have eq:=(sameStar M k z).symm.trans (B15.PositiveCells.StarSamples.original_set (original M) z)
  have count:=congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ (B15.PositiveCells.StarSamples.injective (M.trace k)),
    Finset.card_image_of_injective _ (B15.PositiveCells.StarSamples.injective (original M))] at count
  exact count

/-- The four sides of an actual degree-four link enclose normalized area at
most four. The resulting localized debit dominates its angle-only price. -/
def siteCredit (degree : ℕ) : ℕ :=
  if degree=4 then 1196 else Classification.B16.Individual.StarPayments.credit degree

theorem site_credit {n : ℕ} (D : RadialStrictVoronoiCover n radius) {z : Fin D.m}
    (inside : z∉unitBoundaryCells D.center) :
    (siteCredit (DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z):ℝ)/1000≤∑f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center z,tax D.rho f := by
  by_cases four : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z=4
  · have h:=DiskCovering.N30.Lower.B16.Leaf.four_bound D inside four
    have valence : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card=4:=four
    rw [siteCredit,ite_eq_left four]
    simp only [tax,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
      star_card D.normalizedCover inside,valence]
    change (1196:ℝ)/1000≤(4:ℝ)*maximumArea-_
    linarith only [h,maximum_lower]
  · rw [siteCredit,ite_eq_right four]
    exact Classification.B16.Individual.StarPayments.star_credit D inside

theorem star_bill (z : Fin ((original M).val).m) (inside : z∉unitBoundaryCells ((original M).val).center) :
    r₀^2*((siteCredit (DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) z):ℕ):ℝ)/1000 ≤
      ∑ f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star ((original M).val).center z,((triangleCap:ℝ)*r₀^2-B15.PositiveCells.OriginalRows.originalArea M f) := by
  let T:=B15.PositiveCells.StarSamples.tagged (shape (original M)) (label M z)
  have h:=transfer M (DiskCovering.N30.Lower.B16.StarFaceGeometry.star ((original M).val).center z) T (B15.PositiveCells.StarSamples.original_set (original M) z)
    (siteCredit (DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) z)) (fun k=>sample (M.trace k) _ _ (sameStar M k z)
      (by rw [←sameDegree M k z inside];exact site_credit _ (sameInside M k z inside)))
  linarith only [h]

private theorem pair_bill (z w : Fin ((original M).val).m) (iz : z∉unitBoundaryCells ((original M).val).center)
    (iw : w∉unitBoundaryCells ((original M).val).center) (neq : z≠w)
    (dz : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) z=5) (dw : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) w=5) :
    r₀^2*((540:ℝ)/1000) ≤ ∑ f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star ((original M).val).center z∪DiskCovering.N30.Lower.B16.StarFaceGeometry.star ((original M).val).center w,
      ((triangleCap:ℝ)*r₀^2-B15.PositiveCells.OriginalRows.originalArea M f) := by
  let T:=fun v=>B15.PositiveCells.StarSamples.tagged (shape (original M)) (label M v)
  apply transfer M _ (T z∪T w) _ 540
  · intro k
    let E:=M.trace k
    let a:=atSample M k z
    let b:=atSample M k w
    apply sample E (DiskCovering.N30.Lower.B16.StarFaceGeometry.star E.val.center a∪DiskCovering.N30.Lower.B16.StarFaceGeometry.star E.val.center b)
    · rw [Finset.image_union]
      exact congrArg₂ _ (sameStar M k z) (sameStar M k w)
    · have distinct : a≠b := fun eq=>neq (Fin.ext (by simpa only [a,b,atSample,label,Fin.val_cast] using congrArg Fin.val eq))
      have h:=union_tax E.val.normalizedCover (Classification.OwnerAreaBudget.positive_radius E.val)
        (sameInside M k z iz) (sameInside M k w iw) distinct ((sameDegree M k z iz).trans dz)
        ((sameDegree M k w iw).trans dw)
      linarith only [h]
  · rw [Finset.image_union]
    exact congrArg₂ _ (B15.PositiveCells.StarSamples.original_set (original M) z) (B15.PositiveCells.StarSamples.original_set (original M) w)

variable {k code : ℕ} (R : Rim ((original M).val) k code)

private theorem contained {z : Fin ((original M).val).m} (deep : z∈deepSites ((original M).val).center) :
    DiskCovering.N30.Lower.B16.StarFaceGeometry.star ((original M).val).center z⊆DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces ((original M).val).center R.Q := by
  obtain ⟨interior,nonShell⟩:=Finset.mem_sdiff.mp deep
  intro f hf
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [R.full]
  intro a af
  by_cases eq : z=a
  · exact eq ▸ interior
  · apply mem_interiorSites.mpr
    intro outer
    exact nonShell (Finset.mem_filter.mpr ⟨interior,a,outer,Classification.NineShellEars.face_adjacent ((original M).val) f eq ((mem_star f z).mp hf) af⟩)

/-- The exact total area deficit of the true central triangles on the limiting
trace. All sixteen switches and all triangle witnesses keep their original labels. -/
def coreDeficit : ℝ :=
  ∑ f∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces ((original M).val).center (interiorSites ((original M).val).center),
    ((triangleCap:ℝ)*r₀^2-B15.PositiveCells.OriginalRows.originalArea M f)

/-- Every subscription specifies its true face set. Independent charges
combine only when their physical face sets are disjoint. Two adjacent
five-stars have a separate estimate on their union. -/
inductive Payment : Finset ((original M).val).Face → ℕ → Prop
  | empty : Payment ∅ 0
  | central (a : ℕ) (amount : r₀^2*((a:ℝ)/1000)≤coreDeficit M) :
      Payment (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces ((original M).val).center (interiorSites ((original M).val).center)) a
  | one (z : Fin ((original M).val).m) (deep : z∈deepSites ((original M).val).center) :
      Payment (DiskCovering.N30.Lower.B16.StarFaceGeometry.star ((original M).val).center z) (siteCredit (DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) z))
  | pair (z w : Fin ((original M).val).m) (dz : z∈deepSites ((original M).val).center) (dw : w∈deepSites ((original M).val).center)
      (ne : z≠w) (z5 : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) z=5) (w5 : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) w=5) :
      Payment (DiskCovering.N30.Lower.B16.StarFaceGeometry.star ((original M).val).center z∪DiskCovering.N30.Lower.B16.StarFaceGeometry.star ((original M).val).center w) 540
  | add {F G : Finset ((original M).val).Face} {a b : ℕ} (left : Payment F a) (right : Payment G b)
      (separate : Disjoint F G) : Payment (F∪G) (a+b)

private theorem total_payment {F : Finset ((original M).val).Face} {a : ℕ} (h : Payment M F a) :
    F⊆DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces ((original M).val).center R.Q ∧
      r₀^2*((a:ℝ)/1000)≤∑ f∈F,((triangleCap:ℝ)*r₀^2-B15.PositiveCells.OriginalRows.originalArea M f) := by
  induction h with
  | empty => simp
  | central a amount => exact ⟨by rw [R.full],amount⟩
  | one z hz =>
    refine ⟨contained M R hz,?_⟩
    have h:=star_bill M z (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1)
    linarith only [h]
  | pair z w dz dw ne z5 w5 =>
    exact ⟨Finset.union_subset (contained M R dz) (contained M R dw),pair_bill M z w
      (mem_interiorSites.mp (Finset.mem_sdiff.mp dz).1) (mem_interiorSites.mp (Finset.mem_sdiff.mp dw).1)
      ne z5 w5⟩
  | add _ _ separate left right =>
    refine ⟨Finset.union_subset left.1 right.1,?_⟩
    rw [Finset.sum_union separate,Nat.cast_add,add_div,mul_add]
    exact add_le_add left.2 right.2

/-- Credit is determined by the original labelled core, its link degrees,
and intersections of its actual triangular face sets. -/
def PhysicalCredit (d : ℕ) : Prop :=
  ∃ (F : Finset ((original M).val).Face) (a : ℕ),Payment M F a ∧ d≤a

theorem credit_zero : PhysicalCredit M 0 := ⟨∅,0,.empty,le_rfl⟩

theorem credit_one {z : Fin ((original M).val).m} (hz : z∈deepSites ((original M).val).center) {d : ℕ}
    (enough : d≤siteCredit (DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) z)) : PhysicalCredit M d :=
  ⟨_,_,Payment.one z hz,enough⟩

theorem credit_pair {d : ℕ} (enough : d≤540)
    (two : 2≤((deepSites ((original M).val).center).filter (fun z=>DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) z=5)).card) :
    PhysicalCredit M d := by
  obtain ⟨z,hz,w,hw,ne⟩:=Finset.one_lt_card.mp two
  obtain ⟨dz,z5⟩:=Finset.mem_filter.mp hz
  obtain ⟨dw,w5⟩:=Finset.mem_filter.mp hw
  exact ⟨_,_,Payment.pair z w dz dw ne z5 w5,enough⟩

theorem debit_of_credit {d : ℕ} (available : PhysicalCredit M d) : Debit M R d := by
  obtain ⟨F,a,paid,enough⟩:=available
  have h:=total_payment M R paid
  refine ⟨F,h.1,?_⟩
  have le : (d:ℝ)≤(a:ℝ):=by exact_mod_cast enough
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right le (by norm_num)) (sq_nonneg _)).trans h.2

/-- Payment supported entirely on faces incident to genuine deep sites. -/
def DeepCredit (d : ℕ) : Prop :=
  ∃ (F : Finset ((original M).val).Face) (a : ℕ),Payment M F a ∧ d≤a ∧
    ∀f∈F,∃z∈deepSites ((original M).val).center,z∈f.val

theorem deep_debit_away {d : ℕ} (available : DeepCredit M d) (removed : Finset ((original M).val).Face)
    (shells : ∀f∈removed,f.val⊆shellSites ((original M).val).center) : DebitAway M R removed d := by
  obtain ⟨F,a,paid,enough,support⟩:=available
  obtain ⟨inside,amount⟩:=total_payment M R paid
  have left : F⊆DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces ((original M).val).center R.Q \ removed := by
    intro f hf
    apply Finset.mem_sdiff.mpr
    refine ⟨inside hf,fun cut=>?_⟩
    obtain ⟨z,dz,hit⟩:=support f hf
    exact (Finset.mem_sdiff.mp dz).2 (shells f cut hit)
  have extend:=Finset.sum_le_sum_of_subset_of_nonneg left (fun f _ _=>
    sub_nonneg.mpr (B15.PositiveCells.OriginalRows.face_upper_precise M f))
  have weaken : (d:ℝ)≤a:=by exact_mod_cast enough
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right weaken (by norm_num)) (sq_nonneg _)).trans
    (amount.trans extend)

/-- A checked source price whose debit is paid by the same limiting core
is impossible for the actual measured receiver word. -/
theorem physical_credit (hn : M.diagram.m≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root))
    (full : originalBlock M.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites M.diagram.center)
    (B : DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.Bounded M P full) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0)
    {w : Leg ((original M).val)→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (empty : originalRuns M w=∅)
    {d : ℕ} (available : PhysicalCredit M d) :
    (P.size,DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceCode M P full,d)∉originalHeaders := by
  intro hit
  obtain ⟨i,head⟩:=index_of_header hit
  have size : (entry i).k=P.size:=congrArg Prod.fst head
  have code : (entry i).code=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceCode M P full:=congrArg (fun h : Header=>h.2.1) head
  have debit : (entry i).debit=d:=congrArg (fun h : Header=>h.2.2) head
  have record : Nonempty (Rim ((original M).val) (entry i).k (entry i).code) := by
    rw [size,code];exact source M hn hb P full B zero
  let R':=record.some
  exact settled_row M i R' S A empty (debit.symm ▸ debit_of_credit M R' available)

end
end DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.N30.Lower.B16.LongCells (IsolatedGap)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price
open scoped Classical Fin.NatCast
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (hb : (original M).val.B=16)

theorem owner_at (a : Fin 16) (rev : Bool) (y : Site→Point) (j : Fin 16) :
    circleChart M hb a rev y (own j.val)=reflect rev (originalCenter M ((original M).val.boundary.owner
      (if rev then idx M hb a rev j else idx M hb a rev (j+1)))) := by
  have h:=positions M hb a rev j
  rw [on_owner]
  unfold physicalOwner
  cases rev
  · rw [show idx M hb a false (j+1)=(original M).val.boundary.next (edge M hb a false j) from h.2];rfl
  · rw [show idx M hb a true j=(original M).val.boundary.next (edge M hb a true j) from h.1];rfl

private theorem slot (n : ℕ) : own n=own ((n:Fin 16)).val := by
  change node (16+n%16)=node (16+(n%16)%16)
  rw [Nat.mod_mod]

def namedOwner (i : Fin (original M).val.B) (width : ℕ) (rev : Bool) (j : ℕ) :=
  (original M).val.boundary.owner (afterPin M i ((if rev then width-1-j else j)+1))

theorem first_owner {i t : Fin (original M).val.B} {d : Description} (R : PinReading M hb i t d)
    (y : Site→Point) {j : ℕ} (hj : j<d.width) :
    circleChart M hb (origin M hb i d) d.reversed y (own j)=
      reflect d.reversed (originalCenter M (namedOwner M i d.width d.reversed j)) := by
  rw [slot j,owner_at]
  have l:=R.start j hj.le
  have r:=R.start (j+1) (by omega)
  cases rev : d.reversed
  · simp only [rev,Bool.false_eq_true,ite_false,Nat.cast_add,Nat.cast_one] at r ⊢
    exact congrArg (fun u=>reflect false (originalCenter M ((original M).val.boundary.owner u))) r
  · have k : d.width-j=d.width-1-j+1:=by omega
    simp only [rev,ite_true,k] at l ⊢
    exact congrArg (fun u=>reflect true (originalCenter M ((original M).val.boundary.owner u))) l

theorem second_owner {i t : Fin (original M).val.B} {d : Description} (R : PinReading M hb i t d)
    (y : Site→Point) {j : ℕ} (hj : j<4) :
    circleChart M hb (origin M hb i d) d.reversed y (own (d.chart.2+j))=
      reflect d.reversed (originalCenter M (namedOwner M t 4 d.reversed j)) := by
  rw [slot (d.chart.2+j),owner_at]
  have l:=R.nextCap j hj.le
  have r:=R.nextCap (j+1) (by omega)
  cases rev : d.reversed
  · simp only [rev,Bool.false_eq_true,ite_false,←Nat.add_assoc,Nat.cast_add,Nat.cast_one] at r ⊢
    exact congrArg (fun u=>reflect false (originalCenter M ((original M).val.boundary.owner u))) r
  · have k : 4-j=4-1-j+1:=by omega
    simp only [rev,ite_true,k] at l ⊢
    exact congrArg (fun u=>reflect true (originalCenter M ((original M).val.boundary.owner u))) l

structure OwnerReading (i t : Fin (original M).val.B) (d : Description) : Prop extends PinReading M hb i t d where
  firstOwner : ∀ (y : Site→Point) (j : ℕ),j<d.width →
    circleChart M hb (origin M hb i d) d.reversed y (own j)=
      reflect d.reversed (originalCenter M (namedOwner M i d.width d.reversed j))
  secondOwner : ∀ (y : Site→Point) (j : ℕ),j<4 →
    circleChart M hb (origin M hb i d) d.reversed y (own (d.chart.2+j))=
      reflect d.reversed (originalCenter M (namedOwner M t 4 d.reversed j))

theorem recover_owners {i t : Fin (original M).val.B} {d : Description} (R : PinReading M hb i t d) :
    OwnerReading M hb i t d := ⟨R,fun y _=>first_owner M hb R y,fun y _=>second_owner M hb R y⟩

variable {w : Leg (original M).val→ℝ}
def PlacedOwners (w : Leg (original M).val→ℝ) : Prop := ∀ (G H : IsolatedGap M w),G.first≠H.first →
    (G.inside=1 → H.inside=2 → ∃ k : Fin 10,OwnerReading M hb G.first H.first (.mixed k)) ∧
    (G.inside=2 → H.inside=2 → ∃ k : Fin 9,OwnerReading M hb G.first H.first (.plain k) ∧
      ∀ b : Bool,OwnerReading M hb G.first H.first (.marked k b))

theorem placed_owners (hB : M.diagram.B=16) : ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ PlacedOwners M hb w:=by
  obtain ⟨w,S,R⟩:=all_readings M hb hB
  refine ⟨w,S,?_⟩
  intro G H ne
  obtain ⟨mix,six⟩:=R G H ne
  constructor
  · intro c e
    obtain ⟨k,h⟩:=mix c e
    exact ⟨k,recover_owners M hb h⟩
  · intro c e
    obtain ⟨k,h,b⟩:=six c e
    exact ⟨k,recover_owners M hb h,fun j=>recover_owners M hb (b j)⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Source
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.MinimumStress Classification.FaceStressModel
open B15.PositiveCells DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree
open scoped Classical
noncomputable section

def reversedSite (rev : Bool) (v : Fin 5) : Fin 5 :=
  if rev && decide (v.val<4) then ⟨3-v.val,by omega⟩ else v

def tag (ear : Bool) (j : Fin 3) : Fin 7 := if ear then
  (match j.val with | 0=>5 | 1=>3 | _=>2) else ⟨j.val,by omega⟩

def reversedTag (rev : Bool) (t : Fin 7) : Fin 7 := if rev then
  (match t.val with | 0=>2 | 1=>1 | 2=>0 | 3=>4 | 4=>3 | 5=>6 | _=>5) else t

def reading (ear rev : Bool) : Fin 3 := if ear then (if rev then 2 else 1) else 0

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius) {i : Fin D.B} (P : Bridge D i (path D i 3))

abbrev sixSite (rev : Bool) (v : Fin 5) := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.name D P (reversedSite rev v)

private theorem read_side (rev : Bool) (t : Fin 7) (f : D.Face) (A : Order D P (reversedTag rev t) f) :
    (if rev then (sixSite D P rev (corners t).2.1,sixSite D P rev (corners t).1)
      else (sixSite D P rev (corners t).1,sixSite D P rev (corners t).2.1))∈directedEdges (positiveTriangle f) := by
  cases rev <;> fin_cases t <;> first | exact A.ab | exact A.bc

/-- An entry in the actual cap face list uses the same global reflection on
the triangle order as on the whole owner circle. -/
theorem six_cap (hb : D.B=16) (rev ear : Bool) (F : Filling D P (reading ear rev)) (j : Fin 3) :
    let t:=tag ear j
    let v:=sixSite D P rev
    ∃ f∈capFaces D P,f.val=tagged D P (reversedTag rev t) ∧
      Mark D rev f (v (corners t).1) (v (corners t).2.1) (v (corners t).2.2) := by
  let t:=tag ear j
  let u:=reversedTag rev t
  let s:=sixSite D P rev
  have table : ∀ b c : Bool,∀ p : Fin 3,reversedTag b (tag c p)∈chart (reading c b):=by decide +kernel
  obtain ⟨f,hf,A⟩:=ordered D P hb F u (table rev ear j)
  have triples : ∀ b : Bool,∀ v : Fin 7,
      reversedSite b (corners v).2.2∈vertices (reversedTag b v) ∧
      reversedSite b (corners v).2.2≠reversedSite b (corners v).1 ∧
      reversedSite b (corners v).2.2≠reversedSite b (corners v).2.1:=by decide +kernel
  have info:=triples rev t
  have hit : s (corners t).2.2∈f.val:=A.labels.symm ▸ (in_tag D P hb _ _).mpr info.1
  have edge:=read_side D P rev t f A
  exact ⟨f,hf,A.labels,edge,hit,(distinct D P hb).ne info.2.1,(distinct D P hb).ne info.2.2⟩

theorem six_image (ear rev : Bool) :
    (Finset.univ.image (fun j : Fin 3=>reversedTag rev (tag ear j)))=chart (reading ear rev) := by
  cases ear <;> cases rev <;> decide +kernel

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

/-- The cap witnesses are in the matrix's face-list order; the two additional
kernel sites are recovered from their original positively directed edges. -/
structure SixPacket {C : MinimumCell M w} {six : C.band=.six}
    {B : Bridge (original M).val ((original M).val.boundary.next C.first)
      (path (original M).val ((original M).val.boundary.next C.first) 3)}
    {f g : (original M).val.Face} (S : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.PairedTen.Six M C six B f g) (ear rev : Bool) where
  faces : Fin 3→(original M).val.Face
  tags : ∀ j,(faces j).val=tagged (original M).val B (reversedTag rev (tag ear j))
  allFaces : Finset.univ.image faces=capFaces (original M).val B
  oriented : ∀ j, let c:=corners (tag ear j)
    let z:=sixSite (original M).val B rev
    Mark (original M).val rev (faces j) (z c.1) (z c.2.1) (z c.2.2)
  left : let z:=sixSite (original M).val B rev
    Root M rev (z 0) (z 4) (z (if ear then 2 else 1))
  right : let z:=sixSite (original M).val B rev
    Root M rev (z 4) (z 3) (z 2)
  left_name : left.face=(if rev then g else f)
  right_name : right.face=(if rev then f else g)

theorem six_packet (hb : (original M).val.B=16) {C : MinimumCell M w} {six : C.band=.six}
    {B : Bridge (original M).val ((original M).val.boundary.next C.first)
      (path (original M).val ((original M).val.boundary.next C.first) 3)}
    {f g : (original M).val.Face} (S : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.PairedTen.Six M C six B f g) (two : C.inside=2)
    (ear rev : Bool) (F : Filling (original M).val B (reading ear rev)) : Nonempty (SixPacket M S ear rev) := by
  let D:=(original M).val
  have source:=six_cap D B hb rev ear F
  choose faces mem tags order using source
  have full : Finset.univ.image faces=capFaces D B:=by
    ext v
    constructor
    · intro h;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h;exact mem j
    · intro h
      obtain ⟨t,ht,lab⟩:=(F.complete v).mp h
      rw [←six_image ear rev] at ht
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,Subtype.ext ((tags j).trans lab.symm)⟩
  have far : name D B 3=rightOwner M C:=by
    change D.boundary.owner (path D (D.boundary.next C.first) 3)=D.boundary.owner (afterPin M C.first (C.inside+2))
    rw [two];exact congrArg D.boundary.owner (cap_length M C.first 2)
  have near : name D B 0=leftOwner M C:=rfl
  let r:=reading ear rev
  obtain ⟨⟨l,_,back,dl⟩,⟨u,_,last,dr⟩⟩:=root_tips D B hb F
  have small : ∀ k : Fin 3,leftTip k≠0 ∧ leftTip k≠4 ∧ rightTip k≠4 ∧ rightTip k≠3:=by decide +kernel
  obtain ⟨l0,l4,r4,r3⟩:=small r
  have A : KernelSide M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 2) (name D B 0) B.middle f:=near.symm ▸ S.left
  have Z : KernelSide M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 4) B.middle (name D B 3) g:=far.symm ▸ S.right
  obtain ⟨L,le⟩:=root M A rev back dl ((distinct D B hb).ne l0) ((distinct D B hb).ne l4)
  obtain ⟨R,re⟩:=root M Z rev last dr ((distinct D B hb).ne r4) ((distinct D B hb).ne r3)
  cases rev <;> cases ear
  · exact ⟨⟨faces,tags,full,order,L,R,le,re⟩⟩
  · exact ⟨⟨faces,tags,full,order,L,R,le,re⟩⟩
  · exact ⟨⟨faces,tags,full,order,R,L,re,le⟩⟩
  · exact ⟨⟨faces,tags,full,order,R,L,re,le⟩⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Source
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open Classification.LocalBalance B15.PositiveCells DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.CentralPatch.CentralBarrier
open Classification.ShortSeparator (path)
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ} (C : MinimumCell M w)
variable (eight : C.band=.eight) (K : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.Original M C eight)

structure Sides where
  cap : Fin 3→(original M).val.Face
  other : Fin 3→Fin (original M).val.m
  inside : ∀ i,cap i∈Classification.ThreeEdge.capFaces (original M).val (rawCut M C eight K)
  outside : ∀ i,K.face i∉Classification.ThreeEdge.capFaces (original M).val (rawCut M C eight K)
  read : ∀ i,(K.site i.succ,K.site i.castSucc)∈directedEdges (positiveTriangle (cap i)) ∧
    other i∈(cap i).val ∧ other i≠K.site i.castSucc ∧ other i≠K.site i.succ
  interior : other 1∈Classification.ThreeEdge.insideSites (original M).val (rawCut M C eight K)

theorem original_sides (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) :
    Nonempty (Sides M C eight K):=by
  let D:=(original M).val
  let G:=rawCut M C eight K
  let k:=C.inside+1
  let i:=D.boundary.next C.first
  have ri:=C.room
  have hbD : D.B=16:=(congrArg DiskCovering.Geometry.Radial.RadialStrictVoronoiCover.B M.trace_initial).trans hb
  have slots:=root_edges D G (by omega)
    (by have hr:=C.room;change C.inside+2≤D.B at hr;rw [hbD] at hr ⊢;omega)
  have lf : K.site 0=D.boundary.owner i:=K.first
  have rt : K.site 3=D.boundary.owner (path D i k):=by
    rw [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cap_length M];exact K.last
  have edge (j : Fin 3) : countEdge D G (K.site j.castSucc,K.site j.succ)=∅ ∧
      (countEdge D G (K.site j.succ,K.site j.castSucc)).Nonempty:=by
    fin_cases j
    · change countEdge D G (K.site 0,G.p)=∅ ∧ (countEdge D G (G.p,K.site 0)).Nonempty
      rw [lf];exact slots.1
    · exact slots.2.1
    · change countEdge D G (G.s,K.site 3)=∅ ∧ (countEdge D G (K.site 3,G.s)).Nonempty
      rw [rt];exact slots.2.2
  have extract (j : Fin 3) : ∃ f∈Classification.ThreeEdge.capFaces D G,∃ y : Fin D.m,
      (K.site j.succ,K.site j.castSucc)∈directedEdges (positiveTriangle f) ∧
        y∈f.val ∧ y≠K.site j.castSucc ∧ y≠K.site j.succ:=by
    obtain ⟨f,mem⟩:=(edge j).2
    obtain ⟨c,rev⟩:=Finset.mem_filter.mp mem
    obtain ⟨y,ym,_,_,_,ay,by',_⟩:=directed_edge_owners D.normalizedCover f rev
    exact ⟨f,c,y,rev,ym,ay.symm,by'.symm⟩
  choose g cap y marks using extract
  have exterior (j : Fin 3) : K.face j∉Classification.ThreeEdge.capFaces D G:=by
    intro bad
    have hit : K.face j∈countEdge D G (K.site j.castSucc,K.site j.succ):=
      Finset.mem_filter.mpr ⟨bad,(K.kernel j).edge⟩
    exact Finset.notMem_empty _ ((edge j).1 ▸ hit)
  have p:=original_pair M hb S C eight K
  obtain ⟨f,h,hf,fi,xf,yf,hi,xh,yh⟩:=p
  have same (F : D.Face) (xF : G.p∈F.val) (yF : G.s∈F.val) : F=g 1 ∨ F=K.face 1:=by
    have o:=(directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover F) G.p G.s).mpr
      ⟨G.middle.1,positiveTriangle_vertices F ▸ xF,positiveTriangle_vertices F ▸ yF⟩
    exact o.elim (fun e=>Or.inr (directed_edge_unique D.normalizedCover F _ _ e (K.kernel 1).edge))
      (fun e=>Or.inl (directed_edge_unique D.normalizedCover F _ _ e (marks 1).1))
  have either : f=g 1 ∨ h=g 1:=by
    rcases same f xf yf with e|e
    · exact Or.inl e
    rcases same h xh yh with v|v
    · exact Or.inr v
    exact (hf (v.trans e.symm)).elim
  have core : (g 1).val⊆D.interiorSites:=either.elim (fun eq=>eq ▸ fi) (fun eq=>eq ▸ hi)
  exact ⟨⟨g,y,cap,exterior,marks,Finset.mem_filter.mpr ⟨core (marks 1).2.1,(marks 1).2.2.1,
    (marks 1).2.2.2,g 1,cap 1,(marks 1).2.1⟩⟩⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixOne
open DiskCovering.Geometry.Basic (cross sqNorm vsub)
open B15.PositiveCells
noncomputable section

/-- The two genuine interior pin heights can move only by the footprints
of the two saturated end rods. A common disk supplies both cross distances. -/
theorem chart {Q s c : ℝ} (p : Fin 7→Point) (a b : Point) (ss : 276/1000≤s) (sm : s≤32/100)
    (cs : s^2+c^2=1) (cp : 0<c) (q5 : Q≤5) (start : p 0=(Q*c,-(Q*s))) (finish : p 6=(Q*c,Q*s))
    (unit : ∀i,sqNorm (rodDelta p i)=1) (rise : ∀i,s≤(rodDelta p i).2)
    (turn : ∀ i j,i≤j → cross (rodDelta p i) (rodDelta p j)≤0)
    (ax : Q*c≤a.1) (bx : Q*c≤b.1)
    (ends : let E:=(rodDelta p 5).1-(rodDelta p 0).1
      let J:=(rodDelta p 5).2+(rodDelta p 0).2
      a.2+Q*s+(Q*s-b.2)≤64/25*(c*J-s*E))
    (diam : sqDist a (reflectedTip (p 3) (p 5) (p 4))+
      sqDist b (reflectedTip (p 1) (p 3) (p 2))≤8) : False:=by
  let d:=rodDelta p
  let l:=reflectedTip (p 1) (p 3) (p 2)
  let r:=reflectedTip (p 3) (p 5) (p 4)
  let x:=a.1-r.1
  let y:=r.2-a.2
  let z:=b.1-l.1
  let t:=b.2-l.2
  have cap : (x+z)+(y+t)≤566/100:=by
    have e : x^2+y^2+z^2+t^2≤8:=by
      change (a.1-r.1)^2+(a.2-r.2)^2+((b.1-l.1)^2+(b.2-l.2)^2)≤8 at diam
      dsimp only [x,y,z,t]
      linarith only [diam]
    apply le_of_sq_le_sq _ (by norm_num)
    nlinarith only [e,sq_nonneg (x-z),sq_nonneg (y-t),sq_nonneg (x+z-y-t)]
  have inst : d 0=vsub (p 1) (p 0) ∧ d 1=vsub (p 2) (p 1) ∧
      d 2=vsub (p 3) (p 2) ∧ d 3=vsub (p 4) (p 3) ∧ d 4=vsub (p 5) (p 4) ∧
      d 5=vsub (p 6) (p 5):=⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨d0,d1,d2,d3,d4,d5⟩:=inst
  apply overdraw d ss sm cs cp q5 unit rise turn _ _ _ _ cap
  · rw [d0,d1,d2,d3,d4,d5,start,finish];dsimp [vsub];ring
  · rw [d0,d1,d2,d3,d4,d5,start,finish];dsimp [vsub];ring
  · rw [d0,d2,d3,d5,start,finish]
    dsimp only [x,z,l,r,reflectedTip,vsub,Prod.fst,Prod.snd]
    linarith only [ax,bx]
  · change a.2+Q*s+(Q*s-b.2)≤64/25*(c*((d 5).2+(d 0).2)-s*((d 5).1-(d 0).1)) at ends
    dsimp only
    rw [d0,d2,d3,d5,start,finish]
    rw [d0,d5,start,finish] at ends
    dsimp only [y,t,r,l,reflectedTip,vsub,Prod.fst,Prod.snd] at ends ⊢
    linarith only [ends]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixOne
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.ShortSeparator Classification.BoundaryFacePrices Classification.ShortCaps
open Classification.MinimumStress Classification.FaceStressModel B15.PositiveCells
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation B15.PositiveCells.ShellFan DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns LongCells.Double.Source
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram

def originalSite (v : Fin M.diagram.m) : Fin (((original M).val).m) := M.trace_initial.symm ▸ v
def originalFace (f : M.diagram.Face) : (((original M).val).Face) := M.trace_initial.symm ▸ f

/-- The signed area and each individual radius leg refer to one face of
the original minimizing diagram, in either global circle orientation. -/
def Measured (f : M.diagram.Face) (a b c : Fin M.diagram.m) : Prop :=
  ∀ rev : Bool,
    let p:=placed M rev (originalSite M (if rev then b else a))
    let q:=placed M rev (originalSite M (if rev then a else b))
    let t:=placed M rev (originalSite M c)
    let w:=witness M rev (originalFace M f)
    0<orient p q t ∧ orient p q t/2=B15.PositiveCells.OriginalRows.originalArea M (originalFace M f) ∧
      sqDist w p≤(optimalRadius M.count)^2 ∧ sqDist w q≤(optimalRadius M.count)^2 ∧
      sqDist w t≤(optimalRadius M.count)^2

private theorem transfer {k : ℕ} {A B : RadialStrictVoronoiCover k radius} (eq : A=B)
    {f : A.Face} {a b c : Fin A.m} (h : Mark A false f a b c) :
    Mark B false (eq ▸ f) (eq ▸ a) (eq ▸ b) (eq ▸ c) := by cases eq;exact h

theorem measured {f : M.diagram.Face} {a b c : Fin M.diagram.m} (h : Mark D false f a b c) : Measured M f a b c := by
  intro rev
  let u:=originalSite M (if rev then b else a)
  let v:=originalSite M (if rev then a else b)
  let z:=originalSite M c
  let g:=originalFace M f
  have mark : Mark (original M).val rev g u v z := by
    have m:=transfer M.trace_initial.symm h
    cases rev
    · exact m
    · exact ⟨m.side,m.third,m.cb,m.ca⟩
  have sets:=named M mark
  exact ⟨positive M mark,source_area M mark,cap_leg M rev g (by rw [sets];simp [u]),
    cap_leg M rev g (by rw [sets];simp [v]),cap_leg M rev g mark.third⟩

variable (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P full)

structure Signed (i : Fin P.size) (n : width M P full i=3) : Prop where
  front : ∀ j : Fin 3,Measured M (atom M P full i (j.cast n.symm))
    (O D (path D (first M P i) j.val)) (O D (path D (first M P i) (j.val+1))) (P.vertex i)
  left : Measured M (P.outsideFace (previous P i)) (O D (first M P i)) (P.vertex i) (P.vertex (previous P i))
  right : Measured M (P.outsideFace i) (P.vertex i) (O D (path D (first M P i) 3)) (P.vertex (finRotate P.size i))

theorem signed (i : Fin P.size) (n : width M P full i=3) (H : Patch M P full Z i n) :
    Signed M P full i n := by
  have away (u : Fin P.size) (v : Fin M.diagram.B) : P.vertex u≠O D v := fun eq=>
    mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem u)).1)
      (eq ▸ M.diagram.boundary.owner_boundary v)
  refine ⟨?_,?_,?_⟩
  · intro j
    let a:=path D (first M P i) j.val
    let f:=atom M P full i (j.cast n.symm)
    have labels:=H.soo j
    rw [path_step D _ j.val] at labels ⊢
    exact measured M ⟨DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed M.diagram.boundary M.diagram.normalizedCover M.diagram.rho_half a f
        (by rw [labels];simp [a]) (by rw [labels];simp [a]),
      by rw [labels];simp,away _ _,away _ _⟩
  · let u:=previous P i
    let f:=P.outsideFace u
    have step:=P.outside_edge u
    rw [show finRotate P.size u=i from next_previous P i] at step
    have outer : O D (first M P i)∈(positiveTriangle f).vertices:=by
      rw [positiveTriangle_vertices,H.before];simp
    have cyclic:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid M.diagram.normalizedCover f) step outer
      (away i _).symm (away u _).symm
    have sep:=P.consecutive_ne M.diagram.normalizedCover u
    rw [show finRotate P.size u=i from next_previous P i] at sep
    exact measured M ⟨cyclic.2,by rw [H.before];simp,away u _,sep⟩
  · let j:=path D (first M P i) 3
    let k:=finRotate P.size i
    let f:=P.outsideFace i
    have edge:=P.outside_edge i
    have outside : O D j∈(positiveTriangle f).vertices:=by
      rw [positiveTriangle_vertices,H.after];simp [j]
    have cyclic:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid M.diagram.normalizedCover f) edge outside
      (away k j).symm (away i j).symm
    exact measured M ⟨cyclic.1,by rw [H.after];simp,(P.consecutive_ne M.diagram.normalizedCover i).symm,away k j⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.Basic (length sqNorm)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure (Pin)
open FourDeep.Prices (mirror_dist)
open B18.CappedArc (Node atNode Row Charge book checked)
open scoped Classical Fin.NatCast

variable {k:ℕ} [NeZero k] {b:Pin}

structure Mount (k:ℕ) where
  start : ℤ
  back : Bool
  node : Node→Label k

def Mount.index (m : Mount k) (j : ℕ) := if m.back then m.start-j else m.start+j
def Mount.label (m : Mount k) (j : ℕ) := m.node (atNode j)
def Mount.matches (m : Mount k) (b:Pin) (l : List ℕ) (r : Row) : Bool :=
  decide (m.label 0= .pin (residue (m.index 0)) ∧ m.label r.span= .pin (residue (m.index r.span))) &&
  r.charges.all (fun c=>match c with
    | .rod i j _ => decide (m.label j∈ends b l (m.label i) ∨ m.label i∈ends b l (m.label j))
    | .tie i j k _ => decide (m.label j∈ends b l (m.label i) ∧ m.label k∈ends b l (m.label i))
    | .unit i _ => decide (m.label i= .pin (residue (m.index i)))
    | .sector i j s _ => decide (m.label i= .pin (residue (m.index i)) ∧ m.label j= .pin (residue (m.index j)) ∧
        i≤j ∧ j≤r.span ∧ s.lo≤max 0 (r.lo-(r.span-(j-i:ℚ))*Classification.OwnerWindows.maxTurn) ∧
        min r.hi ((j-i:ℚ)*Classification.OwnerWindows.maxTurn)≤s.hi))

/-- Embed every local fan node into the named switch, owner, shell, SOO and
SSO sites of this particular cyclic reading. -/
def locate (b:Pin) (l:List ℕ) (r:Row) (s:Fin k) (back:Bool) : Mount k :=
  let h:=r.span
  let first:ℤ:=b.val+(if back then ((l.take (s.val+1)).sum:ℤ) else ((l.take s.val).sum:ℤ)-1)
  let idx (t:ℕ):ℤ:=if back then first-t else first+t
  let shell (t:ℕ):ℤ:=if back then (s.val:ℤ)-t else (s.val:ℤ)+t
  let a:=h+1
  let p:=a+h
  let c:=p+r.word.length
  ⟨first,back,fun v=>
    let i:=v.val
    if i<a then .pin (residue (idx i))
    else if i<p then .owner (residue (idx (i-a)+(if back then 0 else 1)))
    else if i<c then .shell (((shell (i-p))%k).toNat:Fin k)
    else if i<c+h-1 then .outer (residue (idx (i-c)+(if back then -1 else 1))-b)
    else .junction (((shell (i-(c+h-1))-(if back then 1 else 0):ℤ)%k).toNat:Fin k)⟩

noncomputable section
variable {l:List ℕ} (F:Collar (k:=k) b l)
def Mount.angle (m : Mount k) (j : ℕ) :=
  if m.back then -turnAt F.x (m.index j) else turnAt F.x (m.index j)

def Mount.point (m : Mount k) (n : Node) := FourDeep.Prices.mirror m.back (F.z (m.node n))

theorem Mount.pinned (m : Mount k) (j : ℕ) (ok : m.label j= .pin (residue (m.index j))) :
    m.point F (atNode j)=boundaryPoint (m.angle F j):=by
  change FourDeep.Prices.mirror m.back (F.z (m.label j))=_
  rw [ok,F.pins]
  cases eq:m.back <;> simp [Mount.angle,eq,FourDeep.Prices.mirror,boundaryPoint,mul_neg]

theorem Mount.step (m : Mount k) (j : ℕ) :
    0≤m.angle F (j+1)-m.angle F j ∧ m.angle F (j+1)-m.angle F j≤(Classification.OwnerWindows.maxTurn:ℝ):=by
  cases eq:m.back
  · have g:=F.gaps (m.start+j)
    simpa only [Mount.angle,Mount.index,eq,Bool.false_eq_true,ite_false,Nat.cast_succ,←add_assoc] using g
  · have g:=F.gaps (m.start-((j:ℤ)+1))
    rw [show m.start-((j:ℤ)+1)+1=m.start-j by omega] at g
    simp only [Mount.angle,Mount.index,eq,ite_true,Nat.cast_succ]
    constructor <;> linarith only [g.1,g.2]

theorem Mount.segment (m : Mount k) {i j : ℕ} (ij : i≤j) :
    0≤m.angle F j-m.angle F i ∧ m.angle F j-m.angle F i≤((j:ℝ)-i)*(Classification.OwnerWindows.maxTurn:ℝ):=by
  induction j, ij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have h:=m.step F j
    rw [Nat.cast_succ]
    constructor <;> linarith only [ih.1,ih.2,h.1,h.2]

/-- Every signed row excludes its full interval on the actual sixteen-switch lift. -/
theorem excludes_checked (r : Row) (valid : r.check=true) (m : Mount k) (ok : m.matches b l r=true) :
    ¬ ((r.lo:ℝ)≤m.angle F r.span-m.angle F 0 ∧ m.angle F r.span-m.angle F 0≤(r.hi:ℝ)):=by
  intro window
  obtain ⟨endsOK,checkedCharges⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨start,stop⟩:=of_decide_eq_true endsOK
  refine r.excludes valid (m.point F) (m.angle F) ?_ (m.pinned F 0 start)
    (m.pinned F r.span stop) window.1 window.2
  intro c hc
  have selected:=List.all_eq_true.mp checkedCharges c hc
  cases c with
  | rod i j _ =>
    obtain h|h:=of_decide_eq_true selected
    · simpa only [B18.CappedArc.Charge.Realized,Mount.point,Mount.label,mirror_dist] using F.rods _ _ h
    · change sqDist _ _≤_
      rw [sqDist_swap]
      simpa only [Mount.point,Mount.label,mirror_dist] using F.rods _ _ h
  | tie i j k _ =>
    obtain ⟨one,two⟩:=of_decide_eq_true selected
    simpa only [B18.CappedArc.Charge.Realized,Mount.point,Mount.label,mirror_dist] using F.ties _ _ one _ two
  | unit i _ =>
    change sqNorm _=1
    rw [m.pinned F i (of_decide_eq_true selected),boundaryPoint_sqNorm]
  | sector i j s _ =>
    obtain ⟨one,two,ij,jh,lower,upper⟩:=of_decide_eq_true selected
    have part:=m.segment F ij
    have before:=m.segment F (Nat.zero_le i)
    have after:=m.segment F jh
    have lo : (s.lo:ℝ)≤max 0 ((r.lo:ℝ)-((r.span:ℝ)-(j-i:ℝ))*(Classification.OwnerWindows.maxTurn:ℝ)):=by exact_mod_cast lower
    have hi : min (r.hi:ℝ) ((j-i:ℝ)*(Classification.OwnerWindows.maxTurn:ℝ))≤(s.hi:ℝ):=by exact_mod_cast upper
    refine ⟨m.pinned F i one,m.pinned F j two,lo.trans (max_le part.1 ?_),(le_min ?_ part.2).trans hi⟩
    · norm_num only [Nat.cast_zero,sub_zero] at before
      linarith only [window.1,before.2,after.2]
    · linarith only [window.2,before.1,after.1]

theorem excludes (r : Row) (member : r∈book) (m : Mount k) (ok : m.matches b l r=true) :
    ¬ ((r.lo:ℝ)≤m.angle F r.span-m.angle F 0 ∧ m.angle F r.span-m.angle F 0≤(r.hi:ℝ)):=
  excludes_checked F r (checked r member) m ok

end
end DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan
end
