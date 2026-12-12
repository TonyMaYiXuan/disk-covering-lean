module

public import DiskCovering.N29.Lower.B17.Bridge.MergeTurns
public import DiskCovering.N29.Lower.B17.ThreeEarsExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (dot length length_nonneg length_sq sqNorm vsub)
open Geometry.Radial (sqDist_swap)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear K10.Classification.SeventeenTen.BridgeChain
open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}

/-- A single angular constraint at an original common handover. -/
theorem footprint_upper {v : ℝ} (vpos : 0<v) : beta B18.Classification.Eighteen.Chord.q v≤Real.arcsin (1/(B18.Classification.Eighteen.Chord.q:ℝ)) := by
  let R := (B18.Classification.Eighteen.Chord.q:ℝ)
  have rp : 1<R := by norm_num [R,B18.Classification.Eighteen.Chord.q]
  have small : 1/R<1 := (div_lt_one (by linarith only [rp])).mpr rp
  have orig := DiskCovering.N29.Lower.Classification.NineDisk.width_le (r:=1/R) (d:=v/R) (by positivity) small (div_pos vpos (by linarith only [rp]))
  have arg : ((v/R)^2+1^2-(1/R)^2)/(2*(v/R)*1)=(v^2+R^2-1^2)/(2*v*R) := by
    field_simp [vpos.ne',show R≠0 by linarith only [rp]]
  unfold Geometry.Circle.CircleDiskCapacity.width at orig
  rw [arg] at orig
  have unscaled := (div_le_div_iff_of_pos_right Real.pi_pos).mp orig
  simpa only [beta,Geometry.Circle.CircleDiskCapacity.width,div_mul_cancel₀ _ Real.pi_ne_zero,R] using unscaled

private theorem principal_join {p q s : Point} {u v : ℝ} (p0 : 0<length p) (q0 : 0<length q) (s0 : 0<length s)
    (pq : Geometry.Basic.SignedAngle.value p q=u) (qs : Geometry.Basic.SignedAngle.value q s=v)
    (inside : u+v∈Set.Ioo (-Real.pi) Real.pi) : Geometry.Basic.SignedAngle.value p s=u+v := by
  let x := Geometry.CentralPatch.DiskRayCone.phase p
  have xrep := Geometry.CentralPatch.DiskRayCone.phase_rep p p0
  have qrep := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=q) p0 xrep
  rw [pq] at qrep
  have srep := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=s) q0 qrep
  rw [qs] at srep
  have diff : (x+u+v)-x=u+v := by ring
  exact (Geometry.Basic.SignedAngle.value_of_polar_lifts p0 s0 xrep srep (diff.symm ▸ inside)).trans diff

/-- The entire original, positive merged sector is the principal signed angle
of its two retained endpoints. The coverage footprint and the two legs
bound the *same* angle. -/
theorem sector (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) {z p : Fin n} (zo : z∉positiveOwners d)
    {a : Slot} {t : Fin 6} (small : t.val≤3) (fit : Fits (ownerSlots D hb z) a t)
    (actual : sideFaces D.labels.1 (positiveOwners d) z=(sides (ownerSlots D hb z)).image (siteFace D hb z))
    (m : Metric (scaled d p) (scaled d (ownerAt D hb a)) (scaled d z) (scaled d (ownerAt D hb (finish a t)))) :
    let Z := fun j : Slot => scaled d (ownerAt D hb j)
    let v := length (Z a)
    let w := length (Z (finish a t))
    let g := mergeTurn D hb z
    Geometry.Basic.SignedAngle.value (Z a) (Z (finish a t))=g ∧ 0≤g ∧ g≤Real.pi ∧
      g≤beta B18.Classification.Eighteen.Chord.q v+beta B18.Classification.Eighteen.Chord.q w+2*((t.val:ℝ)-1)*Real.arcsin (1/(B18.Classification.Eighteen.Chord.q:ℝ)) ∧
      g≤2*Real.arcsin (2/((B18.Classification.Eighteen.Chord.q:ℝ)-1)) := by
  let Z := fun j : Slot => scaled d (ownerAt D hb j)
  let len := fun j : Slot => length (Z j)
  let g := ownerTurn D hb
  let f := fun j : Slot => beta B18.Classification.Eighteen.Chord.q (len j)
  let h := mergeTurn D hb z
  let k := Real.arcsin (1/(B18.Classification.Eighteen.Chord.q:ℝ))
  have radii := DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap
  have far (i : Slot) : 2<len i := DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.radius_large radii i
  have pos (i : Slot) : 0<len i := by linarith only [far i]
  have step (i : Slot) := owner_step_of_large D M cap hb (fun j => by linarith only [far j]) i
  have cost (i : Slot) : g i≤f i+f (tip i) := (step i).2.2
  have sg (i : Slot) : Geometry.Basic.SignedAngle.value (Z i) (Z (tip i))=g i := (step i).2.1
  have g0 (i : Slot) : 0≤g i := (angle_mem_Icc _ _).1
  have g1 (i : Slot) : g i≤448/1000 := by
    have bound (j : Slot) : f j≤224/1000 := (K11.Classification.SeventeenEleven.Ear.Count.prices_sound (radii j)).1
    linarith only [cost i,bound i,bound (tip i)]
  have feet (i : Slot) : f i≤k := footprint_upper (pos i)
  let b := tip a
  let c := tip b
  let e := tip c
  have two : Geometry.Basic.SignedAngle.value (Z a) (Z c)=g a+g b := principal_join (pos a) (pos b) (pos c) (sg a) (sg b)
    ⟨by linarith only [Real.pi_pos,g0 a,g0 b],by linarith only [Real.pi_gt_three,g1 a,g1 b]⟩
  have three : Geometry.Basic.SignedAngle.value (Z a) (Z e)=g a+g b+g c := principal_join (pos a) (pos c) (pos e) two (sg c)
    ⟨by linarith only [Real.pi_pos,g0 a,g0 b,g0 c],by linarith only [Real.pi_gt_three,g1 a,g1 b,g1 c]⟩
  have turns := merge_turn D hb zo small fit actual
  have data : Geometry.Basic.SignedAngle.value (Z a) (Z (finish a t))=h ∧ 0≤h ∧ h≤Real.pi ∧
      h≤f a+f (finish a t)+2*((t.val:ℝ)-1)*k := by
    obtain ⟨s2,s3,f2,f3,ab,ac,bc⟩ := intervals a
    have cases : t=2 ∨ t=3 := by have v := fit.1;rcases (by omega : t.val=2 ∨ t.val=3) with h|h <;> first | exact Or.inl (Fin.ext h) | exact Or.inr (Fin.ext h)
    rcases cases with rfl|rfl
    · rw [s2,Finset.sum_insert (by simpa using ab),Finset.sum_singleton] at turns
      change h=g a+g b at turns;rw [turns,f2]
      norm_num; exact ⟨two,by linarith only [g0 a,g0 b],by linarith only [g1 a,g1 b,Real.pi_gt_three],by linarith only [cost a,cost b,feet b]⟩
    · rw [s3,Finset.sum_insert (by simp [ab,ac]),Finset.sum_insert (by simpa using bc),Finset.sum_singleton] at turns
      change h=g a+(g b+g c) at turns;rw [turns,f3]
      norm_num; exact ⟨by simpa [add_assoc] using three,by linarith only [g0 a,g0 b,g0 c],by linarith only [g1 a,g1 b,g1 c,Real.pi_gt_three],by linarith only [cost a,cost b,cost c,feet b,feet c]⟩
  refine ⟨data.1,data.2.1,data.2.2.1,data.2.2.2,?_⟩
  let W := scaled d p
  have rod {x : Point} (h : length (vsub x W)≤2) : sqDist W x≤(2:ℝ)^2 := by
    rw [sqDist_swap W x]
    change sqNorm (vsub x W)≤(2:ℝ)^2
    rw [←length_sq]
    exact pow_le_pow_left₀ (length_nonneg _) h 2
  have left : sqDist W (Z a)≤(2:ℝ)^2 := rod m.leftRod
  have right : sqDist W (Z (finish a t))≤(2:ℝ)^2 := rod m.rightRod
  have dl := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (by norm_num : (0:ℝ)≤2) (far a) left
  have dr := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (by norm_num : (0:ℝ)≤2) (far (finish a t)) right
  have center : 0<dot W W := by simpa [dot,sqNorm,pow_two] using Geometry.Basic.SignedAngle.norm_pos_of_dot_pos dl
  have plus := Geometry.Basic.SignedAngle.value_add_of_halfPlane dl center dr
  have al := Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : (0:ℝ)≤2) (far a) left
  have ar := Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : (0:ℝ)≤2) (far (finish a t)) right
  have l := le_abs_self (Geometry.Basic.SignedAngle.value (Z a) W)
  have rr := le_abs_self (Geometry.Basic.SignedAngle.value W (Z (finish a t)))
  rw [Geometry.Basic.SignedAngle.abs_value] at l;rw [Geometry.Basic.SignedAngle.abs_value,angle_symm W _] at rr
  have up (j : Slot) : Real.arcsin (2/len j)≤Real.arcsin (2/((B18.Classification.Eighteen.Chord.q:ℝ)-1)) := by
    apply Real.arcsin_le_arcsin
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num [B18.Classification.Eighteen.Chord.q])
    have low := (radii j).1;simpa [DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain.ownerRange] using low
  linarith only [data.1,plus,al,ar,l,rr,up a,up (finish a t)]

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
