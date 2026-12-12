module

public import DiskCovering.N30.Lower.B16.TwoFiveStars
public import DiskCovering.N30.Lower.B17.Base16.Geometry206
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.LimitDiagram Classification.FaceStressModel
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source Filter DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped BigOperators Classical Topology
noncomputable section
variable {m : ℕ} {upper : ℝ} (D : Diagram m upper)

def both (s : Shape m) (a b : Fin m):=B15.PositiveCells.StarSamples.tagged s a∪B15.PositiveCells.StarSamples.tagged s b
theorem both_image (a b : Fin D.val.m) :
    both (shape D) (Fin.cast D.property a) (Fin.cast D.property b)=(DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.val.center a∪DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.val.center b).image (Classification.LimitDiagram.labels D):=by
  rw [both,B15.PositiveCells.StarSamples.original_set,B15.PositiveCells.StarSamples.original_set,Finset.image_union]

theorem pair_sample (a b : Fin m) (ne : a≠b)
    (ai : Fin.cast D.property.symm a∉unitBoundaryCells D.val.center) (bi : Fin.cast D.property.symm b∉unitBoundaryCells D.val.center)
    (av : (B15.PositiveCells.StarSamples.tagged (shape D) a).card=5) (bv : (B15.PositiveCells.StarSamples.tagged (shape D) b).card=5) :
    (∑t∈both (shape D) a b,B15.PositiveCells.StarSamples.value (points D) t)≤
      (((both (shape D) a b).card:ℝ)*(triCap:ℝ)-54/100)*D.val.rho^2:=by
  let z:=Fin.cast D.property.symm a
  let y:=Fin.cast D.property.symm b
  let U:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.val.center z∪DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.val.center y
  have rows : both (shape D) a b=U.image (Classification.LimitDiagram.labels D):=by simpa [U,z,y] using both_image D z y
  have deg (x : Fin m) (hi : Fin.cast D.property.symm x∉unitBoundaryCells D.val.center)
      (v : (B15.PositiveCells.StarSamples.tagged (shape D) x).card=5) : (neighbors D.val.center (Fin.cast D.property.symm x)).card=5:=by
    have eq : B15.PositiveCells.StarSamples.tagged (shape D) x=(DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.val.center (Fin.cast D.property.symm x)).image (Classification.LimitDiagram.labels D):=by
      simpa using B15.PositiveCells.StarSamples.original_set D (Fin.cast D.property.symm x)
    rw [eq,Finset.card_image_of_injective _ (B15.PositiveCells.StarSamples.injective D)] at v
    exact (star_card D.val.normalizedCover hi).symm.trans v
  have payment:=DiskCovering.N30.Lower.B16.TwoFiveStars.union_tax D.val.normalizedCover (Classification.OwnerAreaBudget.positive_radius D.val)
    ai bi (fun e=>ne ((finCongr D.property.symm).injective e)) (deg a ai av) (deg b bi bv)
  change 54/100<∑f∈U,(DiskCovering.N30.Lower.B16.TwoFiveStars.maximumArea-area f D.val.rho) at payment
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at payment
  have upper : DiskCovering.N30.Lower.B16.TwoFiveStars.maximumArea≤(triCap:ℝ):=by
    unfold DiskCovering.N30.Lower.B16.TwoFiveStars.maximumArea triCap
    norm_num only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]
  rw [rows,Finset.sum_image (B15.PositiveCells.StarSamples.injective D).injOn,Finset.card_image_of_injective _ (B15.PositiveCells.StarSamples.injective D)]
  simp only [B15.PositiveCells.StarSamples.sample_value,←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [payment,mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg U.card : (0:ℝ)≤_)]) (sq_nonneg _)

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "r₀" => optimalRadius M.count

theorem pair_limit {a b : Fin (((Classification.MinimumStress.original M).val).m)} (ne : a≠b) (ai : a∈(((Classification.MinimumStress.original M).val).interiorSites)) (bi : b∈(((Classification.MinimumStress.original M).val).interiorSites))
    (da : (neighbors (((Classification.MinimumStress.original M).val).center) a).card=5) (db : (neighbors (((Classification.MinimumStress.original M).val).center) b).card=5) :
    let U:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) a∪DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) b
    (∑f∈U,B15.PositiveCells.OriginalRows.originalArea M f)≤((U.card:ℝ)*(triCap:ℝ)-54/100)*r₀^2:=by
  let D₀:=Classification.MinimumStress.original M
  let A:=Fin.cast D₀.property a
  let B:=Fin.cast D₀.property b
  let U:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) a∪DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) b
  let T:=both (shape D₀) A B
  have rows : T=U.image (Classification.LimitDiagram.labels D₀):=both_image D₀ a b
  have kept (v : Fin (((Classification.MinimumStress.original M).val).m)) (inside : v∈(((Classification.MinimumStress.original M).val).interiorSites)) (d : (neighbors (((Classification.MinimumStress.original M).val).center) v).card=5) (k : ℕ) :
      let i:=Fin.cast D₀.property v
      Fin.cast (M.trace k).property.symm i∉unitBoundaryCells (M.trace k).val.center ∧
      (B15.PositiveCells.StarSamples.tagged (shape (M.trace k)) i).card=5:=by
    let i:=Fin.cast D₀.property v
    have room := mem_interiorSites.mp inside
    constructor
    · intro outside
      have q := (B15.PositiveCells.StarSamples.owner_code (M.trace k) i).mpr outside
      rw [M.frozen k] at q
      exact room (by simpa [i] using (B15.PositiveCells.StarSamples.owner_code D₀ i).mp q)
    · rw [M.frozen k,B15.PositiveCells.StarSamples.original_set,Finset.card_image_of_injective _ (B15.PositiveCells.StarSamples.injective D₀)]
      exact (star_card (((Classification.MinimumStress.original M).val).normalizedCover) room).trans d
  have samples (k : ℕ) : (∑t∈T,B15.PositiveCells.StarSamples.value (points (M.trace k)) t)≤
      ((T.card:ℝ)*(triCap:ℝ)-54/100)*(M.trace k).val.rho^2:=by
    obtain ⟨ia,ka⟩:=kept a ai da k
    obtain ⟨ib,kb⟩:=kept b bi db k
    simpa only [T,M.frozen k] using pair_sample (M.trace k) A B (fun h=>ne ((finCongr D₀.property).injective h)) ia ib ka kb
  have cont : Continuous (fun p : Slot M.count→Point=>∑t∈T,B15.PositiveCells.StarSamples.value p t):=by
    fun_prop [B15.PositiveCells.StarSamples.value,sites,orient,cross,vsub]
  have limit:=le_of_tendsto_of_tendsto' ((cont.tendsto _).comp M.trace_points)
    (tendsto_const_nhds.mul (M.trace_minimum.pow 2)) samples
  have val (f : (((Classification.MinimumStress.original M).val).Face)) : B15.PositiveCells.StarSamples.value M.positions (Classification.LimitDiagram.labels D₀ f)=B15.PositiveCells.OriginalRows.originalArea M f:=by
    simp only [B15.PositiveCells.StarSamples.value,Classification.LimitDiagram.labels,B15.PositiveCells.OriginalRows.originalArea,originalCenter,←M.trace_sites]
  change (∑t∈T,B15.PositiveCells.StarSamples.value M.positions t)≤((T.card:ℝ)*(triCap:ℝ)-54/100)*r₀^2 at limit
  rw [rows,Finset.sum_image (B15.PositiveCells.StarSamples.injective D₀).injOn,Finset.card_image_of_injective _ (B15.PositiveCells.StarSamples.injective D₀)] at limit
  simpa only [val] using limit

variable {w : Leg ((Classification.MinimumStress.original M).val)→ℝ} {C : MinimumCell M w} {h : C.band=.six} {P f g}
variable {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (T : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.Sides M R rev)

def PairHyp (mode : ℕ) : Prop:= mode=7 → T.y∈deepSites (((Classification.MinimumStress.original M).val).center) ∧ T.z∈deepSites (((Classification.MinimumStress.original M).val).center) ∧ T.y≠T.z ∧
  (neighbors (((Classification.MinimumStress.original M).val).center) T.y).card=5 ∧ (neighbors (((Classification.MinimumStress.original M).val).center) T.z).card=5

theorem paid_pair (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16) (hn : (((Classification.MinimumStress.original M).val).m)=30) (ok : PairHyp M R T 7) :
    Fits (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.points M R K hb T) r₀ (pairCharge R.K):=by
  obtain ⟨ay,az,ne,dy,dz⟩:=ok rfl
  let H : Finset (((Classification.MinimumStress.original M).val).Face):=Finset.univ\collarSet R
  let U:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) T.y∪DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) T.z
  have sub : U⊆H:=by
    intro f hf
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hf with a|a
    · exact inner_only M R ay ((mem_star _ _).mp a)
    · exact inner_only M R az ((mem_star _ _).mp a)
  have union:=pair_limit M ne (Finset.mem_sdiff.mp ay).1 (Finset.mem_sdiff.mp az).1 dy dz
  have cap:=Finset.sum_le_sum (s:=H\U) (fun f _=>(B15.PositiveCells.OriginalRows.face_upper_precise M f).trans
    (mul_le_mul_of_nonneg_right (by norm_num [B15.Annulus.tri,triCap] : (B15.Annulus.tri:ℝ)≤(triCap:ℝ)) (sq_nonneg _)))
  have total:=(diagram_faces (Classification.MinimumStress.original M).val).2
  have count : Fintype.card (((Classification.MinimumStress.original M).val).Face)=42:=by have e : Fintype.card (((Classification.MinimumStress.original M).val).Face)=(((Classification.MinimumStress.original M).val).faces.card):=Fintype.card_coe _;omega
  have size:=R.size
  have cardH : H.card=26-R.K:=by
    dsimp only [H]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, count, collar_size R hb];omega
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset sub,Nat.cast_sub (Finset.card_le_card sub),cardH,
    Nat.cast_sub (by omega : R.K≤26)] at cap
  have difference:=Finset.sum_sdiff sub (f:=B15.PositiveCells.OriginalRows.originalArea M)
  have got:=(inner_ledger M R hb hn).1
  change (∑s,shellCross M R s)/2=∑f∈H,B15.PositiveCells.OriginalRows.originalArea M f at got
  change (∑f∈U,B15.PositiveCells.OriginalRows.originalArea M f)≤((U.card:ℝ)*(triCap:ℝ)-54/100)*r₀^2 at union
  simp only [Fits,pairCharge,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,zero_add]
  rw [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.shell_value]
  push_cast at cap ⊢
  nlinarith only [union,cap,difference,got]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep
end
