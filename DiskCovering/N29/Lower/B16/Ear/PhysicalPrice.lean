module

public import DiskCovering.N29.Lower.B16.SingleEarMatrixPath
public import DiskCovering.N29.Lower.B16.SingleEarAccount

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Matrix
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix (bonus budget cell cover paid path statePrice threshold)
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed advance angle_total fromSlot ordered rimRow side toSlot η)
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (cross length vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.OriginalArea Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot radii)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=16} {i : Slot}

/-- Numerics price the exact original disk scale and the actual common endpoint
radii on both seven-step paths. Every angle and triangle below comes from R. -/
theorem floor_with {B : Type} (cell : B→Bounds) (threshold : Bool→B→B→ℚ) (statePrice : ℚ) (supply : ℝ)
    (cover : ∀ {x : ℝ},Contains ownerRange x → ∃ i : B,Contains (cell i) x)
    (complete : ∀ (b:Bool) i j,DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.run (bonus b) ⟨η,DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope,threshold b i j⟩ (cell i) (cell j) ⟨0,1⟩ 40=true)
    (path : ∀ bin : Fin 15→B,(statePrice:ℝ)≤∑ k:Fin 15,(threshold (decide (k=0)) (bin k) (bin (k+1)):ℝ))
    (budget : supply<(statePrice:ℝ)+2*((DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope:ℝ)+(η:ℝ))*(3141592/1000000:ℝ))
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i)
    (R : Compressed D hb i) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    supply<DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.demand R T := by
  let z:=fun s:Slot=>scaled d (ownerAt D hb s)
  let v:=fun k:Fin 15=>length (z (fromSlot i k))
  let δ:=advance D hb i
  let f:=rimRow D hb i R.w
  let b:=fun k:Fin 15=>decide (k=0)
  let val:=fun k:Fin 15=>cross (z (fromSlot i k)) (z (toSlot i k))/2-(area T d (f k)+(η:ℝ)*innerAngle d (f k))
  choose bin hit using fun k:Fin 15=>cover (radii D hb M coarse cap (fromSlot i k))
  have paid (k:Fin 15) : (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope:ℝ)*δ k+(threshold (b k) (bin k) (bin (k+1)):ℝ)≤val k := by
    let dx:=length (vsub (z (fromSlot i k)) (z (toSlot i k)))
    let θ:=innerAngle d (f k)
    obtain ⟨rad,dp,r0,r1,θpos,sine,law,area,flux⟩:=side M coarse cap one R T pos k
    have ord:=ordered M coarse cap one k
    have angle : Geometry.Basic.VectorAngle.angle (z (fromSlot i k)) (z (toSlot i k))=δ k := ord.2.1
    have grow : δ k≤beta B18.Classification.Eighteen.Chord.q (v k)+beta B18.Classification.Eighteen.Chord.q (v (k+1))+(bonus (b k):ℝ) := by
      have bound : δ k≤beta B18.Classification.Eighteen.Chord.q (v k)+beta B18.Classification.Eighteen.Chord.q (v (k+1))+(if k=0 then 45/100 else 0) :=
        ord.2.2.2.1
      by_cases zero : k=0
      · simpa [b,bonus,zero] using bound
      · simpa [b,bonus,zero] using bound
    have loc : DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.Local (bonus (b k)) (v k) (v (k+1)) (δ k) dx rad θ (DiskCovering.N29.Lower.Classification.OriginalArea.area T d (f k)) :=
      ⟨ord.1,angle ▸ (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).2,grow,dp,r0,r1,θpos,sine,law,area⟩
    obtain ⟨a,ia⟩:=B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap (fromSlot i k))
    obtain ⟨c,ic⟩:=B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap (toSlot i k))
    have max : ((DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.Price.angles false).get a:ℝ)+((DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.Price.angles false).get c:ℝ)≤45/100 := by
      have h := (Rat.cast_le (K:=ℝ)).2 (DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.Price.amounts a c).2.2.2.2
      push_cast at h
      exact h
    have feet:=add_le_add (DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.Price.endpoint false ia) (DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.Price.endpoint false ic)
    change beta B18.Classification.Eighteen.Chord.q (v k)+beta B18.Classification.Eighteen.Chord.q (v (k+1))≤_ at feet
    have add : (bonus (b k):ℝ)≤45/100 := by cases b k <;> norm_num [bonus]
    have lim : Contains (⟨0,1⟩:Bounds) (δ k) := ⟨by simpa using ord.1,by push_cast;linarith only [grow,feet,max,add]⟩
    have data:=DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.run_sound loc 40 (hit k) (hit (k+1)) lim (complete (b k) (bin k) (bin (k+1)))
    change (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope:ℝ)*δ k+(threshold (b k) (bin k) (bin (k+1)):ℝ)≤v k*v (k+1)*Real.sin (δ k)/2-
      (DiskCovering.N29.Lower.Classification.OriginalArea.area T d (f k)+(η:ℝ)*θ) at data
    change _≤cross (z (fromSlot i k)) (z (toSlot i k))/2-(DiskCovering.N29.Lower.Classification.OriginalArea.area T d (f k)+(η:ℝ)*θ)
    rw [flux];exact data
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>paid k)
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at all
  have p:=path bin
  have wind:=mul_le_mul_of_nonneg_left (angle_total (D:=D) (hb:=hb) (i:=i) M) (show 0≤(DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope:ℝ) by norm_num [DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope])
  have πmin:=(mul_le_mul_of_nonneg_left (show (3141592/1000000:ℝ)≤Real.pi by linarith only [Real.pi_gt_d6])
    (show 0≤2*((DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope:ℝ)+(η:ℝ)) by norm_num [η,DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope]))
  change supply<(∑ k,val k)+2*(η:ℝ)*Real.pi
  change (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope:ℝ)*(∑ k,δ k)+(∑ k:Fin 15,(threshold (decide (k=0)) (bin k) (bin (k+1)):ℝ))≤∑ k,val k at all
  change (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope:ℝ)*(2*Real.pi)≤(DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope:ℝ)*(∑ k,δ k) at wind
  linarith only [p,all,wind,budget,πmin]

end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Matrix
