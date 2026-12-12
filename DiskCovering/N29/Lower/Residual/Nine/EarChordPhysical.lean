module

public import DiskCovering.N29.Lower.Residual.Nine.EarChordCell
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedLoss
public import DiskCovering.N29.Lower.Residual.Nine.EarExterior

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open Bridge.Receiver.BridgeLeaf (Slot nextOwner ownerAt rim17 turnLimit)
open Geometry.Basic (cross length length_sq sqDist_eq)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Ear B17.Classification.SeventeenEleven.Ear.Compound
open Classification.OriginalArea Exact.Interval
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {hb : (positiveOwners d).card=17}

theorem quadratic {p q : Point} (t : ℝ) (ang : Geometry.Basic.SignedAngle.value p q=t) :
    sqDist p q=(length p-length q)^2+2*length p*length q*(1-Real.cos t) := by
  have g:=Geometry.Basic.VectorAngle.gram p q
  rw [←Geometry.Basic.SignedAngle.cos_value,ang] at g
  rw [Geometry.Basic.sqDist_eq,←length_sq,←length_sq,g];ring

/-- Consecutive vertices of the physically clipped owner cycle retain one
particular SOO face, its true common perpendicular center and its unsigned side length. -/
theorem original (E : B17.K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (i : Slot) (on : i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) :
    let j:=B17.K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i
    let Z:=fun k => scaled d (ownerAt D hb k)
    let g:=B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i
    let z:=sqDist (Z i) (Z j)
    0≤g ∧ g≤Real.pi ∧ Geometry.Basic.SignedAngle.value (Z i) (Z j)=g ∧ 0≤z ∧ z≤4 ∧
      z=(length (Z i)-length (Z j))^2+2*length (Z i)*length (Z j)*(1-Real.cos g) ∧
      (B18.Classification.Eighteen.Chord.q:ℝ)^2*raw T d (B17.K11.Classification.SeventeenEleven.Ear.Many.face E i)≤capacity z ∧
      (i∉origins D hb → g≤B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit false (length (Z i))+B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit false (length (Z j))) := by
  let S:=origins D hb;let j:=B17.K11.Classification.SeventeenEleven.Ear.Many.next S i;let o:=ownerAt D hb
  let Z:=fun k=>scaled d (o k);let g:=B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i
  have owned (k : Slot) : o k∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have ne : i≠j := by
    have idx:=(by decide : ∀ k : Slot,k≠nextOwner (tip k) ∧ k≠tip k) i
    unfold j B17.K11.Classification.SeventeenEleven.Ear.Many.next;split <;> first | exact idx.1 | exact idx.2
  have face : B17.K11.Classification.SeventeenEleven.Ear.Many.face E i=({o i,o j,E.w i}:Finset (Fin n)) := by
    simp only [B17.K11.Classification.SeventeenEleven.Ear.Many.face,B17.K11.Classification.SeventeenEleven.Ear.Many.ends,Finset.image_insert,Finset.image_singleton,o,j,S];ext x;simp;tauto
  have addr:=E.actual i on
  change B17.K11.Classification.SeventeenEleven.Ear.Many.face E i∈D.labels.1 at addr
  have limb:=physical M cap T (i:=o i) (j:=o j) (k:=E.w i) ((rim17 D hb).1.ne ne) (fun eq => (E.non i on) (eq ▸ owned i))
    (fun eq => (E.non i on) (eq ▸ owned j)) (face ▸ addr)
  have large (k : Slot) : 1<length (Z k) :=
    (by norm_num : (1:ℝ)<2).trans (radius_large (owner_radii D hb M coarse cap) k)
  have H (k : Slot) := owner_step_of_large D M cap hb large k
  have ang : Geometry.Basic.SignedAngle.value (Z i) (Z j)=g := by
    by_cases h : i∈S
    · have c:=B17.Classification.SeventeenThreeEars.skip (owner_radii D hb M coarse cap) M cap h
      simpa [j,B17.K11.Classification.SeventeenEleven.Ear.Many.next,g,B17.K11.Classification.SeventeenEleven.Ear.Many.advance,S,h,tip,nextOwner,show i+1+1=i+2 by abel] using c.1
    · simpa [j,B17.K11.Classification.SeventeenEleven.Ear.Many.next,g,B17.K11.Classification.SeventeenEleven.Ear.Many.advance,S,h,tip] using (H i).2.1
  have pos : 0≤g := by
    dsimp only [g,B17.K11.Classification.SeventeenEleven.Ear.Many.advance];split_ifs
    · exact add_nonneg (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1 (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
    · rw [add_zero]
      exact (Geometry.Basic.VectorAngle.angle_mem_Icc (Z i) (Z (tip i))).1
  have pi : g≤Real.pi := by
    have bound:=(Geometry.Basic.VectorAngle.angle_mem_Icc (Z i) (Z j)).2
    rw [←Geometry.Basic.SignedAngle.abs_value,ang,abs_of_nonneg pos] at bound;exact bound
  refine ⟨pos,pi,ang,limb.1,limb.2.1,quadratic _ ang,?_,?_⟩
  · rw [face];exact limb.2.2
  · intro h;simpa [j,B17.K11.Classification.SeventeenEleven.Ear.Many.next,g,B17.K11.Classification.SeventeenEleven.Ear.Many.advance,h,tip,S,B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit] using (H i).2.2

/-- A single selected slab consumes the original pair and the original SOO triangle
simultaneously. The remaining finite optimization supplies only the choice of slab. -/
theorem charge (E : B17.K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (i : Slot) (on : i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) {A B : Bounds} {p : ℚ}
    (v : Band) (ok : valid v=true) (safe : SharedSide.safe A B p v)
    (left : Contains A (length (scaled d (ownerAt D hb i))))
    (right : Contains B (length (scaled d (ownerAt D hb (B17.K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i)))))
    (phase : (v.l:ℝ)≤B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i ∧ B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i≤(v.h:ℝ)) :
    (p:ℝ)*B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i+(net A B p v:ℝ)≤
      cross (scaled d (ownerAt D hb i)) (scaled d (ownerAt D hb (B17.K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i)))/2-
        (B18.Classification.Eighteen.Chord.q:ℝ)^2*raw T d (B17.K11.Classification.SeventeenEleven.Ear.Many.face E i) := by
  obtain ⟨_,_,ang,lo,hi,data,face,_⟩:=original E M coarse cap T i on
  have estimate:=net_sound v ok safe left right phase data lo hi
  have orient:=Geometry.Basic.SignedAngle.cross_value (scaled d (ownerAt D hb i)) (scaled d (ownerAt D hb (B17.K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i)))
  rw [ang] at orient;nlinarith only [estimate,face,orient]

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
