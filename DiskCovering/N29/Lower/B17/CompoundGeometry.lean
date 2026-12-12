module

public import DiskCovering.N29.Lower.B17.CompoundEar
public import DiskCovering.N29.Lower.B17.CompoundPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound
open K11.Classification.SeventeenEleven.Ear (face owner_step_of_large owners start tip triangle)
open K11.Classification.SeventeenEleven (edge_legs m ownerTurn scaled w)
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (cross dot length length_nonneg length_sq sqNorm vsmul vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea Exact.Interval K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

def quad (i : Slot) : Finset Slot := {i,i+1,i+2,i+3}
def turn3 (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (i : Slot) :=
  ownerTurn D hb i+ownerTurn D hb (i+1)+ownerTurn D hb (i+2)

private theorem common : ∀ i : Slot,∀ s : Bool,∀ k∈quad i,k=middle i s ∨
    (k∈shape i s ∧ middle i s∈shape i s) ∨
    (k∈start (origin i s) ∧ middle i s∈start (origin i s)) := by decide

def OwnerRadii (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) : Prop :=
  ∀ k : Slot,Contains ownerRange (length (scaled d (ownerAt D hb k)))

theorem owner_radii (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) : OwnerRadii D hb := by
  intro k
  have own := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem (ownerAt D hb) (Finset.mem_univ k)
  have rad := DiskCovering.N29.Lower.Classification.AnnularPrice.original_radius M coarse cap own
  norm_num [DiskCovering.N29.Lower.Classification.AnnularPrice.owners,ownerRange,DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain.far,DiskCovering.N29.Lower.Classification.OriginalArea.p,scaled,
    DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q,B18.Classification.Eighteen.Chord.q,Contains] at rad ⊢
  exact rad

theorem radius_large (data : OwnerRadii D hb) (k : Slot) : 2<length (scaled d (ownerAt D hb k)) := by
  have lo := (data k).1
  norm_num [ownerRange,B18.Classification.Eighteen.Chord.q] at lo;linarith only [lo]

theorem jump (data : OwnerRadii D hb) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    {i : Slot} {s : Bool} (actual : face D hb i s∈D.labels.1) :
    let z := fun k => scaled d (ownerAt D hb k)
    Geometry.Basic.SignedAngle.value (z i) (z (i+3))=turn3 D hb i ∧
      turn3 D hb i≤Real.arcsin (1/length (z i))+Real.arcsin (1/length (z (i+3))) := by
  let o := ownerAt D hb
  let z := fun k => scaled d (o k)
  let g := middle i s
  have far (k : Slot) : 2<length (z k) := radius_large data k
  have marked := (Finset.mem_filter.mp (mate D hb actual)).2
  have positive (k : Slot) (m : k∈quad i) : 0<dot (z g) (z k) := by
    by_cases same : k=g
    · rw [same,show dot (z g) (z g)=sqNorm (z g) by dsimp [dot,sqNorm];ring,←length_sq]
      exact sq_pos_of_pos (by linarith only [far g])
    have adj : o k∈neighbors D.labels.1 (o g) := by
      rcases common i s k m with e|⟨a,b⟩|⟨a,b⟩
      · exact (same e).elim
      · exact adjacent_of_face actual ((rim17 D hb).1.ne (Ne.symm same)) (Finset.mem_image_of_mem _ b) (Finset.mem_image_of_mem _ a)
      · exact adjacent_of_face marked ((rim17 D hb).1.ne (Ne.symm same)) (Finset.mem_image_of_mem _ b) (Finset.mem_image_of_mem _ a)
    have near := edge_legs D M.covering cap adj
    exact Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=2) (by norm_num) (far _) (by
      simpa only [length_sq,sqDist,sqNorm,vsub,z] using pow_le_pow_left₀ (length_nonneg _) near 2)
  have step (k : Slot) : Geometry.Basic.SignedAngle.value (z k) (z (k+1))=ownerTurn D hb k := (owner_step_of_large D M cap hb (fun j => by linarith only [far j]) k).2.1
  have a := step i
  have b := step (i+1)
  have c := step (i+2)
  rw [show i+1+1=i+2 by abel] at b
  rw [show i+2+1=i+3 by abel] at c
  have p := positive i (by simp [quad])
  have t := positive (i+1) (by simp [quad])
  have u := positive (i+2) (by simp [quad])
  have v := positive (i+3) (by simp [quad])
  have join : Geometry.Basic.SignedAngle.value (z i) (z (i+3))=turn3 D hb i := by
    unfold turn3
    linarith only [a,b,c,Geometry.Basic.SignedAngle.value_add_of_halfPlane p t u,Geometry.Basic.SignedAngle.value_add_of_halfPlane p u v]
  refine ⟨join,?_⟩
  obtain ⟨w,inDisk,rods⟩ := D.face_rods M.covering actual
  let W := vsmul (B18.Classification.Eighteen.Chord.q:ℝ) w
  have leg (k) (hit : k∈shape i s) : sqDist W (z k)≤(1:ℝ)^2 := by
    rw [sqDist_swap];simpa only [one_pow,z,o,scaled,W] using K11.Classification.SeventeenEleven.Domain.small M cap (rods _ (Finset.mem_image_of_mem _ hit)).1
  have l := leg i (by simp [shape])
  have r := leg (i+3) (by simp [shape])
  have dotL := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=1) (by norm_num) (show 1<length (z i) by linarith only [far i]) l
  have dotR := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=1) (by norm_num) (show 1<length (z (i+3)) by linarith only [far (i+3)]) r
  have dotW : 0<dot W W := by simpa [dot,sqNorm,pow_two] using Geometry.Basic.SignedAngle.norm_pos_of_dot_pos dotL
  have add := Geometry.Basic.SignedAngle.value_add_of_halfPlane dotL dotW dotR
  have left := Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : 0≤(1:ℝ)) (show 1<length (z i) by linarith only [far i]) l
  have right := Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : 0≤(1:ℝ)) (show 1<length (z (i+3)) by linarith only [far (i+3)]) r
  have pl := le_abs_self (Geometry.Basic.SignedAngle.value (z i) W)
  have pr := le_abs_self (Geometry.Basic.SignedAngle.value W (z (i+3)))
  rw [Geometry.Basic.SignedAngle.abs_value] at pl;rw [Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.VectorAngle.angle_symm W _] at pr
  linarith only [add,join,pl,pr,left,right]

theorem rim_area (a : Orientation D.labels) (pos : ∀ f,0<tripleArea d (a.val f)) {u v w : Fin n}
    (uv : u≠v) (uw : u≠w) (vw : v≠w) (rim : (u,v)∈D.labels.2) (row : ({u,v,w}:Finset (Fin n))∈D.labels.1) :
    DiskCovering.N29.Lower.Classification.OriginalArea.area a d {u,v,w}=(cross (scaled d u) (scaled d v)+cross (scaled d v) (scaled d w)+cross (scaled d w) (scaled d u))/2 := by
  have h := rim_raw a uv uw vw rim row
  rw [raw,dite_eq_left row] at h
  have sg : 0≤orient (d u) (d v) (d w) := by linarith only [pos ⟨_,row⟩,h]
  rw [area_three a pos row]
  change |orient (p d u) (p d v) (p d w)|/2=_
  simp only [p,scaled_orient,abs_of_nonneg (mul_nonneg (sq_nonneg _) sg)]
  dsimp [scaled,cross,vsmul,orient,vsub,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q,B18.Classification.Eighteen.Chord.q];ring

def removed (i : Slot) : Finset Slot := {i,i+1,i+2}
theorem surgery (a : Orientation D.labels) (pos : ∀ f,0<tripleArea d (a.val f)) {i : Slot} {s : Bool}
    (actual : face D hb i s∈D.labels.1) :
    let z := fun k => scaled d (ownerAt D hb k)
    (∑ k∈removed i,cross (z k) (z (k+1))/2)-cross (z i) (z (i+3))/2=
      DiskCovering.N29.Lower.Classification.OriginalArea.area a d (face D hb i s)+DiskCovering.N29.Lower.Classification.OriginalArea.area a d (triangle D hb (origin i s)) := by
  let o := ownerAt D hb
  let z := fun k => scaled d (o k)
  have rim (k : Slot) : (o k,o (k+1))∈D.labels.2 := (rim17 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have gen := (Finset.mem_filter.mp (mate D hb actual)).2
  have calcArea (k l : Slot) (kl : k≠l) (nxt : k+1≠l)
      (row : ({o k,o (k+1),o l}:Finset (Fin n))∈D.labels.1) := rim_area a pos
    ((rim17 D hb).1.ne ((by decide : ∀ k : Slot,k≠k+1) k)) ((rim17 D hb).1.ne kl) ((rim17 D hb).1.ne nxt) (rim k) row
  have h := (by decide : ∀ i : Slot,i≠i+1 ∧ i≠i+2 ∧ i≠i+3 ∧ i+1≠i+2 ∧ i+1≠i+3 ∧ i+2≠i+3) i
  obtain ⟨n01,n02,n03,n12,n13,n23⟩ := h
  have e2 : i+1+1=i+2 := by abel
  have e3 : i+2+1=i+3 := by abel
  have turn (x y : Point) : cross x y= -cross y x := by dsimp [cross];ring
  have plain : (∑ k∈removed i,cross (z k) (z (k+1))/2)=
      cross (z i) (z (i+1))/2+cross (z (i+1)) (z (i+2))/2+cross (z (i+2)) (z (i+3))/2 := by
    simp [removed,n01,n02,n12,e2,e3];ring
  cases s
  · have f : face D hb i false={o (i+2),o (i+3),o i} := by
      ext k
      simp [face,shape,middle,o,or_comm,or_left_comm]
    have g : triangle D hb (origin i false)={o i,o (i+1),o (i+2)} := by simp [triangle,start,origin,tip,nextOwner,e2,o]
    have x := calcArea (i+2) i n02.symm (e3.symm ▸ n03.symm) (e3.symm ▸ (f ▸ actual))
    rw [e3] at x
    have y := calcArea i (i+2) n02 n12 (g ▸ gen)
    change (∑ k∈removed i,cross (z k) (z (k+1))/2)-cross (z i) (z (i+3))/2=_
    rw [f,g,x,y,plain];dsimp only [z]
    rw [turn (scaled d (o (i+3))) (scaled d (o i)),turn (scaled d (o (i+2))) (scaled d (o i))];ring
  · have f : face D hb i true={o i,o (i+1),o (i+3)} := by simp [face,shape,middle,o]
    have g : triangle D hb (origin i true)={o (i+1),o (i+2),o (i+3)} := by simp [triangle,start,origin,tip,nextOwner,e2,e3,o]
    have x := calcArea i (i+3) n03 n13 (f ▸ actual)
    have y := calcArea (i+1) (i+3) n13 (e2.symm ▸ n23) (e2.symm ▸ (g ▸ gen))
    rw [e2] at y
    change (∑ k∈removed i,cross (z k) (z (k+1))/2)-cross (z i) (z (i+3))/2=_
    rw [f,g,x,y,plain];dsimp only [z]
    rw [turn (scaled d (o (i+3))) (scaled d (o i)),turn (scaled d (o (i+3))) (scaled d (o (i+1)))];ring
end
end DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound
