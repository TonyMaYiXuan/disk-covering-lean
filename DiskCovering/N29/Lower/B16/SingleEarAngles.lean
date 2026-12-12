module

public import DiskCovering.N29.Lower.B16.SingleEarBalance

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (cross length vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.OriginalArea Exact.Interval
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot radii turn step)
open DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
def advance (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=16) (i : Slot) (k : Fin 15) :=
  turn D hb (fromSlot i k)+(if k=0 then turn D hb (i+1) else 0)

theorem angle_total (M : CappedMinimum 29 n r d) :
    2*Real.pi≤∑ k,advance D hb i k := by
  simp only [advance,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    turn_split, DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.rim_turns D hb M]

/-- The angular restriction differs only on the jump, at its same two actual radial
bins. The middle owner's two ordinary handover footprints cost at most .45 radians. -/
theorem ordered (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (unique : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (j : Fin 15) :
    let z:=fun s=>scaled d (ownerAt D hb s);let a:=fromSlot i j;let b:=toSlot i j
    let δ:=advance D hb i j
    0≤δ ∧ Geometry.Basic.VectorAngle.angle (z a) (z b)=δ ∧ Geometry.Basic.SignedAngle.value (z a) (z b)=δ ∧
      δ≤beta B18.Classification.Eighteen.Chord.q (length (z a))+beta B18.Classification.Eighteen.Chord.q (length (z b))+(if j=0 then 45/100 else 0) ∧
      (j=0 → δ≤Real.arcsin (1/length (z a))+Real.arcsin (1/length (z b))) := by
  let z:=fun k:Slot=>scaled d (ownerAt D hb k)
  have large (k) : 1<length (z k) := by
    have h:=(radii D hb M coarse cap k).1;norm_num [ownerRange,B18.Classification.Eighteen.Chord.q] at h;linarith only [h]
  by_cases zero : j=0
  · subst j
    have ab:=(by decide : ∀ i:Slot,fromSlot i 0=i ∧ toSlot i 0=i+2) i
    have orig : i∈DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.origins D hb := unique.1.symm ▸ Finset.mem_singleton_self i
    obtain ⟨delta,limit⟩:=DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.skip D hb M cap large i (Finset.mem_filter.mp orig).2
    have p0 : 0≤turn D hb i+turn D hb (i+1) := add_nonneg (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1 (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
    have abs:=Geometry.Basic.SignedAngle.abs_value (z i) (z (i+2))
    change Geometry.Basic.SignedAngle.value (z i) (z (i+2))=turn D hb i+turn D hb (i+1) at delta
    rw [delta,abs_of_nonneg p0] at abs
    have l:=(step D hb M cap large i).2.2;have r':=(step D hb M cap large (i+1)).2.2
    rw [show i+1+1=i+2 by abel] at r'
    obtain ⟨c,hit⟩:=B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap (i+1))
    have mid:=SixteenThreeOwner.Price.endpoint false hit
    have max : ((SixteenSmallEar.Price.angles false).get c:ℝ)+((SixteenSmallEar.Price.angles false).get c:ℝ)≤45/100 := by
      have h := (Rat.cast_le (K:=ℝ)).2 (SixteenThreeOwner.Price.amounts c c).2.2.2.2
      push_cast at h
      exact h
    change beta B18.Classification.Eighteen.Chord.q (length (z (i+1)))≤_ at mid
    simp only [advance,ab.1,ab.2,ite_true,true_implies]
    refine ⟨p0,abs.symm,delta,?_,limit⟩
    linarith only [l,r',mid,max]
  · let a:=fromSlot i j
    have ab:=(layout i).2.2.2 j zero
    obtain ⟨_,sg,up⟩:=step D hb M cap large a
    simp only [advance,ab.1,zero,ite_false,add_zero,false_implies,and_true]
    exact ⟨(Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1,rfl,sg,up⟩

/-- Radius, sine law, squared chord and original nonowner angle for a clipped side.
The fifteen applications reference different original SOO faces, including the physical
mate of the removed ear on the diagonal. -/
theorem side (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (unique : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (R : Compressed D hb i) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (j : Fin 15) :
    let z:=fun s=>scaled d (ownerAt D hb s);let a:=fromSlot i j;let b:=toSlot i j
    let f:=rimRow D hb i R.w j;let s:=length (z a);let t:=length (z b);let δ:=advance D hb i j
    let L:=length (vsub (z a) (z b));let θ:=innerAngle d f
    ∃ ρ:ℝ,0<L ∧ 0≤ρ ∧ ρ≤1 ∧ θ∈Set.Ioo 0 Real.pi ∧ L=2*ρ*Real.sin θ ∧
      L^2=(s-t)^2+4*s*t*(Real.sin (δ/2))^2 ∧ area T d f≤ρ^2*(Real.sin (2*θ)/2+Real.sin θ) ∧
      cross (z a) (z b)=s*t*Real.sin δ := by
  let o:=ownerAt D hb;let a:=o (fromSlot i j);let b:=o (toSlot i j);let w:=R.w j
  have aO : a∈positiveOwners d := (OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem o (Finset.mem_univ _)
  have bO : b∈positiveOwners d := (OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem o (Finset.mem_univ _)
  have out:=R.outside j
  have aw : w≠a := by
    intro e
    apply out
    change w∈positiveOwners d
    rw [e]
    exact aO
  have bw : w≠b := by
    intro e
    apply out
    change w∈positiveOwners d
    rw [e]
    exact bO
  have ab : a≠b := (OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ((layout i).2.1 j).2
  have eq : rimRow D hb i R.w j=({w,a,b}:Finset (Fin n)) := by simp [rimRow,base,key,w,a,b,o]
  have row:=eq ▸ R.face j
  have apex:=DiskCovering.N29.Lower.Classification.AnnularPrice.original_apex D M cap T pos aw bw ab row
  have members : ({w,a,b}:Finset (Fin n))\positiveOwners d={w} := by
    ext k
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|rfl,h⟩
      · rfl
      · exact (h aO).elim
      · exact (h bO).elim
    · rintro rfl;exact ⟨Or.inl rfl,out⟩
  have angle : innerAngle d (rimRow D hb i R.w j)=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d {w,a,b} w := by rw [eq,innerAngle,members,Finset.sum_singleton]
  obtain ⟨ρ,dp,R0,R1,th,sine,upper⟩:=apex
  have adv:=ordered M coarse cap unique j
  let x:=scaled d a;let y:=scaled d b
  have law:=DiskCovering.N29.Lower.Classification.AnnularPrice.sector_law x y
  have unsigned : Geometry.Basic.VectorAngle.angle x y=advance D hb i j := adv.2.1
  have signed : Geometry.Basic.SignedAngle.value x y=advance D hb i j := adv.2.2.1
  rw [unsigned] at law
  have flux:=Geometry.Basic.SignedAngle.cross_value x y;rw [signed] at flux
  change ∃ ρ:ℝ,0<length (vsub x y) ∧ 0≤ρ ∧ ρ≤1 ∧ innerAngle d (rimRow D hb i R.w j)∈Set.Ioo 0 Real.pi ∧
    length (vsub x y)=2*ρ*Real.sin (innerAngle d (rimRow D hb i R.w j)) ∧
    length (vsub x y)^2=(length x-length y)^2+4*length x*length y*(Real.sin (advance D hb i j/2))^2 ∧
    area T d (rimRow D hb i R.w j)≤ρ^2*(Real.sin (2*innerAngle d (rimRow D hb i R.w j))/2+
      Real.sin (innerAngle d (rimRow D hb i R.w j))) ∧ cross x y=length x*length y*Real.sin (advance D hb i j)
  rw [angle,eq]
  exact ⟨ρ,dp,R0,R1,th,sine,law,upper,flux⟩

end
end DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar
