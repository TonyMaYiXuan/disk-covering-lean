module

public import DiskCovering.N29.Lower.B16.FourLeafPrice
public import DiskCovering.N29.Lower.B16.ThreeOwnerGeometry
public import DiskCovering.N29.Lower.B16.Leaf.Endpoints

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open Geometry.Radial (sqDist_swap)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot turn step radii rim_turns)
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim}
variable (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=16)

def atSlot (i : Slot) (j : Fin 4) : Slot := i+(j.val:Slot)
def row (x : Fin n) (s : Slot) : Finset (Fin n) := {ownerAt D hb s,ownerAt D hb (s+1),x}
def Fan (x : Fin n) (i : Slot) : Prop := x∉positiveOwners d ∧ ∀ j : Fin 4,row D hb x (atSlot i j)∈D.labels.1
def sweep (i : Slot) := turn D hb i+turn D hb (i+1)+turn D hb (i+2)+turn D hb (i+3)

theorem arc (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (i : Slot) :
    let z:=fun j=>scaled d (ownerAt D hb j)
    0≤sweep D hb i ∧ Geometry.Basic.SignedAngle.value (z i) (z (i+4))=sweep D hb i := by
  let z:=fun j=>scaled d (ownerAt D hb j);let δ:=turn D hb
  have big (j:Slot) : 1<length (z j) := by
    have h:=(radii D hb M coarse cap j).1;norm_num [ownerRange,B18.Classification.Eighteen.Chord.q] at h;linarith only [h]
  have positive (j:Slot) : 0<length (z j) := by linarith only [big j]
  have signed (k:Slot) : Geometry.Basic.SignedAngle.value (z k) (z (k+1))=δ k := (step D hb M cap big k).2.1
  have lim (j:Slot) : 0≤δ j ∧ δ j≤45/100 := by
    obtain ⟨a,l⟩:=B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap j)
    obtain ⟨b,r'⟩:=B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap (j+1))
    have t0 : 0≤δ j := (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
    exact ⟨t0,SixteenThreeOwner.Price.small l r' t0 (step D hb M cap big j).2.2⟩
  obtain ⟨a,_,h0⟩ := Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (positive i)
  have h1:=Geometry.Basic.SignedAngle.second_endpoint_phase (q:=z (i+1)) (positive i) h0
  rw [signed] at h1
  have h2:=Geometry.Basic.SignedAngle.second_endpoint_phase (q:=z ((i+1)+1)) (positive (i+1)) h1
  rw [signed,show i+1+1=i+2 by abel] at h2
  have h3:=Geometry.Basic.SignedAngle.second_endpoint_phase (q:=z ((i+2)+1)) (positive (i+2)) h2
  rw [signed,show i+2+1=i+3 by abel] at h3
  have h4:=Geometry.Basic.SignedAngle.second_endpoint_phase (q:=z ((i+3)+1)) (positive (i+3)) h3
  rw [signed,show i+3+1=i+4 by abel] at h4
  have aa:=lim i;have bb:=lim (i+1);have cc:=lim (i+2);have dd:=lim (i+3)
  have range : a+δ i+δ (i+1)+δ (i+2)+δ (i+3)-a∈Set.Ioo (-Real.pi) Real.pi := by
    constructor <;> linarith only [aa.1,bb.1,cc.1,dd.1,aa.2,bb.2,cc.2,dd.2,Real.pi_gt_d2]
  have chain:=Geometry.Basic.SignedAngle.value_of_polar_lifts (positive i) (positive (i+4)) h0 h4 range
  change 0≤δ i+δ (i+1)+δ (i+2)+δ (i+3) ∧ Geometry.Basic.SignedAngle.value (z i) (z (i+4))=δ i+δ (i+1)+δ (i+2)+δ (i+3)
  constructor <;> linarith only [aa.1,bb.1,cc.1,dd.1,chain]

theorem rods (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {i : Slot} {x : Fin n} (fan : Fan D hb x i) :
    let z:=fun j=>scaled d (ownerAt D hb j);let X:=scaled d x
    length (vsub (z i) X)≤2 ∧ length (vsub (z (i+4)) X)≤2 := by
  let o:=ownerAt D hb
  have different (s) : o s≠x := fun e=>fan.1 (e ▸ ((OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem o (Finset.mem_univ s)))
  have a:=fan.2 0;have b:=fan.2 3
  have a0 : atSlot i 0=i := by simp [atSlot]
  have b4 : atSlot i 3+1=i+4 := (by decide : ∀ i:Slot,atSlot i 3+1=i+4) i
  have left : x∈neighbors D.labels.1 (o i) := adjacent_of_face a (different i) (by simp [row,a0,o]) (by simp [row])
  have right : x∈neighbors D.labels.1 (o (i+4)) := adjacent_of_face b (different _) (by simp [row,b4,o]) (by simp [row])
  exact ⟨edge_legs D M.covering cap left,edge_legs D M.covering cap right⟩

theorem limit (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) {i : Slot} {x : Fin n}
    (fan : Fan D hb x i) : let z:=fun j=>scaled d (ownerAt D hb j)
    sweep D hb i≤Real.arcsin (2/length (z i))+Real.arcsin (2/length (z (i+4))) := by
  let z:=fun j=>scaled d (ownerAt D hb j);let X:=scaled d x
  have big (j:Slot) : 2<length (z j) := by
    have h:=(radii D hb M coarse cap j).1;norm_num [ownerRange,B18.Classification.Eighteen.Chord.q] at h;linarith only [h]
  have legs:=rods D hb M cap fan
  have sq (s:Slot) (l : length (vsub (z s) X)≤2) : sqDist X (z s)≤(2:ℝ)^2 := by
    rw [sqDist_swap]
    simpa only [length_sq,sqDist,sqNorm,vsub] using pow_le_pow_left₀ (length_nonneg _) l 2
  have left:=DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : 0≤(2:ℝ)) (big i) (sq i legs.1)
  have right:=DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : 0≤(2:ℝ)) (big (i+4)) (sq _ legs.2)
  have a:=arc D hb M coarse cap i
  have abs:=Geometry.Basic.SignedAngle.abs_value (z i) (z (i+4));rw [a.2,abs_of_nonneg a.1] at abs
  have tri : Geometry.Basic.VectorAngle.angle (z i) (z (i+4))≤Geometry.Basic.VectorAngle.angle (z i) X+Geometry.Basic.VectorAngle.angle X (z (i+4)) := by
    simp only [DiskCovering.Energy.SupportCapacity.CircumcircleChordBudget.angle_eq_inner];exact InnerProductGeometry.angle_le_angle_add_angle _ _ _
  rw [Geometry.Basic.VectorAngle.angle_symm X _] at tri
  linarith only [abs,tri,left,right]
end
end DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf
