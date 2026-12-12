module

public import DiskCovering.N29.Lower.B17.ThreeEarsPrice
public import DiskCovering.N29.Lower.Classification.OriginalRimOrientation
meta import DiskCovering.N29.Lower.B17.ThreeEarsPrice

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss
open Bridge.Receiver.BridgeLeaf (Slot nextOwner ownerAt rim17 turnLimit)
open Geometry.Basic (cross length vsmul)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.K11.Classification.SeventeenEleven.Ear B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain
open B17.Classification.SeventeenEleven.Ear.Compound Classification.OriginalArea Exact.Interval
open scoped BigOperators Classical
noncomputable section

def rate : ℚ := 219/20
def debit : ℚ := 681/500
def allowance : ℚ := 251/50
def theta : Vector ℚ 48 := Vector.ofFn (fun i => B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (B17.Classification.SeventeenThreeEars.cell i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem grid : ∀ i j : Fin 48,let u:=theta.get i+theta.get j
    u≤1 ∧ -debit≤u*min 0 ((B17.Classification.SeventeenThreeEars.cell i).lo*(B17.Classification.SeventeenThreeEars.cell j).lo/2*(1-u^2/6)-rate) := by native_decide

theorem edge {i j : Fin 48} {x y t : ℝ}
    (left : Contains (B17.Classification.SeventeenThreeEars.cell i) x) (right : Contains (B17.Classification.SeventeenThreeEars.cell j) y)
    (pos : 0≤t) (cap : t≤B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit false x+B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit false y) :
    (rate:ℝ)*t-(debit:ℝ)≤x*y/2*Real.sin t := by
  obtain ⟨ca,pa⟩ := B17.Classification.SeventeenThreeEars.rows false i
  obtain ⟨cb,pb⟩ := B17.Classification.SeventeenThreeEars.rows false j
  let I:=B17.Classification.SeventeenThreeEars.cell i
  let J:=B17.Classification.SeventeenThreeEars.cell j
  let u:=B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false I+B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false J
  have limited : t≤(u:ℝ) := by
    apply cap.trans
    simpa only [u,I,J,Rat.cast_add] using (add_le_add (B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound ca pa left) (B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound cb pb right))
  have atTheta (k : Fin 48) : theta.get k=B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (B17.Classification.SeventeenThreeEars.cell k) := by
    change (Vector.ofFn (fun j => B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (B17.Classification.SeventeenThreeEars.cell j)))[k.val]=_
    exact Vector.getElem_ofFn k.isLt
  have wc : u≤1 ∧ -debit≤u*min 0 (I.lo*J.lo/2*(1-u^2/6)-rate) := by
    simpa only [atTheta,u,I,J] using grid i j
  have top : (u:ℝ)≤1 := by exact_mod_cast wc.1
  have cube := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos limited 2) pos
  have slope : (1-(u:ℝ)^2/6)*t≤Real.sin t := by nlinarith only [cube,Real.sin_ge_sub_cube pos]
  have sine := Real.sin_nonneg_of_nonneg_of_le_pi pos (limited.trans (top.trans (by linarith only [Real.pi_gt_d2])))
  have ix : 0≤(I.lo:ℝ) := by exact_mod_cast pa.le
  have iy : 0≤(J.lo:ℝ) := by exact_mod_cast pb.le
  have prod := mul_le_mul left.1 right.1 iy (ix.trans left.1)
  have expense := mul_le_mul_of_nonneg_right prod sine
  have warped := mul_le_mul_of_nonneg_left slope (mul_nonneg ix iy)
  let k:ℝ:=(I.lo:ℝ)*(J.lo:ℝ)/2*(1-(u:ℝ)^2/6)-(rate:ℝ)
  have price : -(debit:ℝ)≤(u:ℝ)*min 0 k := by
    have cast := (Rat.cast_le (K:=ℝ)).2 wc.2
    simpa only [k,Rat.cast_mul,Rat.cast_div,Rat.cast_neg,Rat.cast_min,Rat.cast_zero,
      Rat.cast_sub,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using cast
  have mid := (mul_le_mul_of_nonpos_right limited (min_le_left 0 k)).trans
    (mul_le_mul_of_nonneg_left (min_le_right 0 k) pos)
  dsimp [k] at mid
  nlinarith only [price.trans mid,warped,expense]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {hb : (positiveOwners d).card=17}

/-- The same 17 physical owner cross products control the unused area in every
subset of the 39 genuine faces, with no dependence on the shell word or ear positions. -/
theorem subset (hb : (positiveOwners d).card=17) (M : CappedMinimum 29 n r d) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (F : FaceSet n) (sub : F⊆D.labels.1) :
    (∑ f∈F,raw T d f)≤F.card*(faceCap:ℝ)*r^2 ∧
    (F.card*(faceCap:ℝ)-(allowance:ℝ))*r^2≤∑ f∈F,raw T d f := by
  let o:=ownerAt D hb
  let Z:=fun i : Slot => scaled d (o i)
  have rad := owner_radii D hb M coarse cap
  choose bin hit using fun i => B17.Classification.SeventeenThreeEars.cover (rad i)
  have ea (i : Slot) : (rate:ℝ)*ownerTurn D hb i-(debit:ℝ)≤cross (Z i) (Z (nextOwner i))/2 := by
    have H := owner_step_of_large D M cap hb (fun k => by linarith only [radius_large rad k]) i
    have pw := edge (hit i) (hit (nextOwner i)) (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1 H.2.2
    have eq := Geometry.Basic.SignedAngle.cross_value (Z i) (Z (nextOwner i))
    rw [H.2.1] at eq
    change (rate:ℝ)*ownerTurn D hb i-(debit:ℝ)≤
      length (Z i)*length (Z (nextOwner i))/2*Real.sin (ownerTurn D hb i) at pw
    linarith only [pw,eq]
  have pay := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ:Finset Slot)) => ea i)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at pay
  have circle := border_turn D hb M
  have staged : (39*(faceCap:ℝ)-(allowance:ℝ))≤∑ i : Slot,cross (Z i) (Z (nextOwner i))/2 := by
    norm_num [rate,debit,faceCap,allowance] at pay ⊢
    linarith only [pay,circle,Real.pi_gt_d6]
  have coeff : (0:ℝ)≤39*(faceCap:ℝ)-(allowance:ℝ) := by norm_num [faceCap,allowance]
  have small : (B18.Classification.Eighteen.Chord.q:ℝ)*r≤1 := by
    have qpos : (0:ℝ)≤(B18.Classification.Eighteen.Chord.q:ℝ) := by norm_num [B18.Classification.Eighteen.Chord.q]
    have capR := mul_le_mul_of_nonneg_left cap qpos
    norm_num [B18.Classification.Eighteen.Chord.q,Root.cap] at capR ⊢
    linarith only [capR]
  have sq : (B18.Classification.Eighteen.Chord.q:ℝ)^2*r^2≤1 := by
    have nn : 0≤(B18.Classification.Eighteen.Chord.q:ℝ)*r := mul_nonneg (by norm_num [B18.Classification.Eighteen.Chord.q]) M.covering.1
    simpa [mul_pow] using pow_le_pow_left₀ nn small 2
  have re : (B18.Classification.Eighteen.Chord.q:ℝ)^2*(∑ f∈D.labels.1,raw T d f)=∑ i : Slot,cross (Z i) (Z (nextOwner i))/2 := by
    rw [raw_stokes,(rim17 D hb).2.2,Finset.sum_image]
    · rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
      dsimp [Z,scaled,vsmul,cross,o];ring
    · intro i _ j _ eq;exact (rim17 D hb).1 (congrArg Prod.fst eq)
  rw [←re] at staged
  have total : (39*(faceCap:ℝ)-(allowance:ℝ))*r^2≤∑ f∈D.labels.1,raw T d f := by
    apply le_of_mul_le_mul_left (a:=(B18.Classification.Eighteen.Chord.q:ℝ)^2) _ (by norm_num [B18.Classification.Eighteen.Chord.q])
    calc
      _ = (39*(faceCap:ℝ)-(allowance:ℝ))*((B18.Classification.Eighteen.Chord.q:ℝ)^2*r^2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left sq coeff).trans_eq (mul_one _)
      _ ≤ _ := staged
  have upper (s : FaceSet n) (h : s⊆D.labels.1) : (∑ f∈s,raw T d f)≤(s.card:ℝ)*(faceCap:ℝ)*r^2 := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_assoc] using Finset.sum_le_sum (fun f (hf : f∈s) => raw_cap T M.covering (h hf))
  refine ⟨upper F sub,?_⟩
  have tail := upper (D.labels.1\F) (Finset.sdiff_subset)
  have split := Finset.sum_sdiff sub (f:=raw T d)
  have card := Finset.card_sdiff_add_card_eq_card sub
  have n39 : D.labels.1.card=39 := by have H:=D.incidences.face_count;omega
  rw [n39] at card
  have sizes : (((D.labels.1\F).card:ℝ)+(F.card:ℝ))=39 := by exact_mod_cast card
  have scaledSize := congrArg (fun u : ℝ => u*(faceCap:ℝ)*r^2) sizes
  linarith only [tail,split,total,scaledSize]

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss
