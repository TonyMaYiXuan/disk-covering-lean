module

public import DiskCovering.N26.Lower.Residual.StarAssociations
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N26.Lower.Residual.StarAssociations

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.Envelope
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (length)

open DiskCovering.Exact.Interval DiskCovering.N26.Lower.Residual.Star.Radical Geometry.Basic.VectorAngle Geometry.Circle.HarmonicCircleMass
open scoped Classical
noncomputable section

def priceO (o : Bounds) : ℚ := pOuter*testUp Q o+pTest*testUp testR o

theorem priceO_sound {o : Bounds} (hp : 0<o.lo) {O : ℝ} (ho : Contains o O) :
    ownerCost O≤(priceO o:ℝ) := by
  have a := testUp_sound (R:=Q) (by norm_num [Q]) hp ho
  have b := testUp_sound (R:=testR) (by norm_num [testR]) hp ho
  unfold ownerCost priceO
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left a (by norm_num [pOuter]))
    (mul_le_mul_of_nonneg_left b (by norm_num [pTest]))

def associationCell (t : Bounds) (v : ℚ) (lo hi : ℚ) : Bool :=
  let o : Bounds := ⟨lo,hi⟩
  let e := endpointUp o t + pTest*testUp testR t
  let own := priceO o
  let both := e+max own (own/2-repeatFix/2)
  decide (t.hi<lo-2 ∨
    (2<lo ∧ 1<t.lo ∧ both≤ordinaryFar ∧ (2+E<t.lo ∨ both+pStar*v≤ordinaryNear)))

def checkT (t : Bounds) (v : ℚ) : Bool :=
  (decide (2+E<t.lo) || starCheck t v) &&
    smallTree (associationCell t v) 21 (326/100) (427/100)

/-- The geometric input to one radial cell uses the owner and the real Voronoi
witness on the same shell edge. The near sector has its own distance to the
same deep center. -/
structure Association where
  O : ℝ
  T : ℝ
  X : ℝ
  S : ℝ
  near : Bool
  w : Point
  x : Point
  o_range : O∈Set.Icc (326/100:ℝ) (427/100)
  t_range : T∈Set.Icc (126/100:ℝ) (427/100)
  x_range : X∈Set.Icc (0:ℝ) (E:ℝ)
  projected : |T-S|≤X
  actual_t : T=length x/workingUpper
  actual_w : workingUpper*(O-1)≤length w
  actual_rod : sqDist x w≤workingUpper^2
  feasible : O-2≤T
  bridge : near=true → 0<S ∧ S≤2

def Association.star (a : Association) : ℝ :=
  if a.near then capMass (b:ℝ) 1 a.T a.S (a.X^2) else 0

def Association.value (a : Association) (m : ℕ) : ℝ :=
  angle a.w a.x+(pTest:ℝ)*testAperture (testR:ℝ) a.T+(pStar:ℝ)*a.star+
    ownerCost a.O/m

theorem checkT_sound {t : Bounds} {v : ℚ} (ok : checkT t v=true) (a : Association)
    (ht : Contains t a.T) {m : ℕ} (hm : m=1 ∨ m=2) :
    a.value m ≤ (shellLimit a.near:ℝ)+(if m=2 then (repeatFix:ℝ)/2 else 0) := by
  obtain ⟨st,ot⟩ := Bool.and_eq_true_iff.mp ok
  have star (hn : a.near=true) : a.star ≤ (v:ℝ) := by
    obtain ⟨pos,phys⟩ := a.bridge hn
    have bound : a.T≤2+(E:ℝ) := by linarith [(abs_le.mp a.projected).2,a.x_range.2]
    rcases Bool.or_eq_true_iff.mp st with too|sv
    · have hq : 2+E<t.lo := of_decide_eq_true too
      have hr : 2+(E:ℝ)<t.lo := by exact_mod_cast hq
      linarith only [bound,ht.1,hr]
    · simpa [Association.star,hn] using starCheck_sound sv ht pos a.x_range.1 a.x_range.2 a.projected phys
  apply (smallTree_sound (P:=fun u => u=a.O → a.value m ≤
    (shellLimit a.near:ℝ)+(if m=2 then (repeatFix:ℝ)/2 else 0)) ?_ ot
    (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using a.o_range)) rfl
  intro lo hi ok O ho eq
  subst O
  simp only [associationCell,decide_eq_true_eq] at ok
  rcases ok with bad|⟨pos,tpos,far,near⟩
  · have v : (t.hi:ℝ)<(lo:ℝ)-2 := by exact_mod_cast bad
    linarith only [v,ht.2,ho.1,a.feasible]
  have p : (0:ℚ)<lo := by linarith
  have pp : (0:ℚ)<t.lo := by linarith
  have w : workingUpper*((lo:ℝ)-1)≤length a.w := by
    apply le_trans _ a.actual_w
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ho.1 _) workingUpper_pos.le
  have axe := endpointUp_sound (o:=⟨lo,hi⟩) pos tpos w (a.actual_t ▸ ht) a.actual_rod
  have O' := priceO_sound p ho
  have T' := testUp_sound (R:=testR) (by norm_num [testR]) pp ht
  let Z := (endpointUp ⟨lo,hi⟩ t:ℝ)+(pTest:ℝ)*(testUp testR t:ℝ)
  let W := (priceO ⟨lo,hi⟩:ℝ)
  have base : angle a.w a.x+(pTest:ℝ)*testAperture (testR:ℝ) a.T≤Z :=
    add_le_add axe (mul_le_mul_of_nonneg_left T' (by norm_num [pTest]))
  have k : 0≤(pStar:ℝ) := by norm_num [pStar]
  have f : Z+max W (W/2-(repeatFix:ℝ)/2)≤(ordinaryFar:ℝ) := by
    simpa only [Z,W,pTest,Rat.cast_add,Rat.cast_mul,Rat.cast_max,Rat.cast_sub,
      Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr far
  have n (hn : a.near=true) : Z+max W (W/2-(repeatFix:ℝ)/2)+(pStar:ℝ)*(v:ℝ)≤(ordinaryNear:ℝ) := by
    rcases near with too|ok
    · have p0 : 2+(E:ℝ)<t.lo := by exact_mod_cast too
      linarith only [p0,(a.bridge hn).2,(abs_le.mp a.projected).2,a.x_range.2,ht.1]
    · simpa only [Z,W,pTest,Rat.cast_add,Rat.cast_mul,Rat.cast_max,Rat.cast_sub,
        Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr ok
  have hpart : ownerCost a.O/m≤max W (W/2-(repeatFix:ℝ)/2)+
      (if m=2 then (repeatFix:ℝ)/2 else 0) := by
    rcases hm with rfl|rfl
    · simpa using O'.trans (le_max_left W (W/2-(repeatFix:ℝ)/2))
    · change ownerCost a.O/2 ≤ max W (W/2-(repeatFix:ℝ)/2)+(repeatFix:ℝ)/2
      calc ownerCost a.O/2 ≤ W/2 := div_le_div_of_nonneg_right O' (by norm_num)
        _ = (W/2-(repeatFix:ℝ)/2)+(repeatFix:ℝ)/2 := by ring
        _ ≤ _ := add_le_add (le_max_right W (W/2-(repeatFix:ℝ)/2)) le_rfl
  let refund : ℝ := if m=2 then (repeatFix:ℝ)/2 else 0
  unfold Association.value
  cases hn : a.near with
  | false =>
    simp only [Association.star,hn,Bool.false_eq_true,ite_false,mul_zero,add_zero,shellLimit]
    apply (add_le_add base hpart).trans
    rw [←add_assoc]
    exact add_le_add f (le_refl refund)
  | true =>
    simp only [shellLimit,ite_true]
    calc
      _ ≤ (Z+(pStar:ℝ)*(v:ℝ)) + (max W (W/2-(repeatFix:ℝ)/2)+refund) :=
        add_le_add (add_le_add base (mul_le_mul_of_nonneg_left (star hn) k)) hpart
      _ = (Z+max W (W/2-(repeatFix:ℝ)/2)+(pStar:ℝ)*(v:ℝ))+refund := by ac_rfl
      _ ≤ _ := add_le_add (n hn) (le_refl refund)

inductive Table where
  | leaf (v : ℕ)
  | split (l r : Table)
  deriving Inhabited

def readTable : ℕ → Exact.Certificate.CompactStream.Reader Table
  | 0 => fun _ => none
  | fuel+1 => fun c => do
    let (v,c) ← Exact.Certificate.CompactStream.readNat c
    if v=0 then
      let (l,c) ← readTable fuel c
      let (r,c) ← readTable fuel c
      return (.split l r,c)
    else return (.leaf (v-1),c)

def verifyTable : Table → ℚ → ℚ → Bool
  | .leaf v,l,h => checkT ⟨l,h⟩ (v/100000)
  | .split a b,l,h => verifyTable a l ((l+h)/2) && verifyTable b ((l+h)/2) h

theorem verifyTable_sound (f : Table) {l h} (ok : verifyTable f l h=true) (a : Association)
    (ht : Contains ⟨l,h⟩ a.T) {m : ℕ} (hm : m=1 ∨ m=2) :
    a.value m ≤ (shellLimit a.near:ℝ)+(if m=2 then (repeatFix:ℝ)/2 else 0) := by
  induction f generalizing l h with
  | leaf v => exact checkT_sound ok a ht hm
  | split left right ih jh =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    by_cases mid : a.T≤(((l+h)/2:ℚ):ℝ)
    · exact ih hl ⟨ht.1,mid⟩
    · exact jh hr ⟨le_of_not_ge mid,ht.2⟩

def verifyCode (p : Exact.Certificate.CompactStream.Payload) : Bool :=
  match Exact.Certificate.CompactStream.parse p (readTable 22) with
  | some f => verifyTable f (126/100) (427/100)
  | none => false

theorem verifyCode_sound {p : Exact.Certificate.CompactStream.Payload} (ok : verifyCode p=true) (a : Association)
    {m : ℕ} (hm : m=1 ∨ m=2) : a.value m≤(shellLimit a.near:ℝ)+(if m=2 then (repeatFix:ℝ)/2 else 0) := by
  cases he : Exact.Certificate.CompactStream.parse p (readTable 22) with
  | none => simp [verifyCode,he] at ok
  | some f =>
    exact verifyTable_sound f (by simpa only [verifyCode,he] using ok) a
      (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using a.t_range) hm

set_option maxHeartbeats 0 in
private theorem unused_checked : smallTree (fun l h =>
    decide (0<l ∧ priceO ⟨l,h⟩≤unused)) 21 (326/100) (427/100)=true := by native_decide

theorem unused_bound {O : ℝ} (ho : O∈Set.Icc (326/100:ℝ) (427/100)) :
    ownerCost O≤(unused:ℝ) := by
  apply smallTree_sound (P:=fun o => ownerCost o≤(unused:ℝ)) (fun h x hx => ?_) unused_checked
    (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using ho)
  obtain ⟨p,up⟩ := of_decide_eq_true h
  exact (priceO_sound p hx).trans (by exact_mod_cast up)

end
end DiskCovering.N26.Lower.Residual.Star.Envelope
