module

public import DiskCovering.N24.Lower.B14.M23Tree
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N24.Lower.B14.M23Edge
open DiskCovering.Geometry.Basic (cross)
open Exact.Certificate.CompactStream Exact.Interval

structure Endpoint where
  clo : Int
  chi : Int
  slo : Int
  shi : Int
deriving Inhabited
def readEnd : Reader Endpoint := fun c => do
  let (a,c) ← readInt c
  let (b,c) ← readInt c
  let (d,c) ← readInt c
  let (e,c) ← readInt c
  return (⟨a,b,d,e⟩,c)
def million (i : Int) : ℚ := i/1000000
def turn (j : Nat) : ℚ := j/2048
def endCheck (e : Array Endpoint) (j : Nat) : Bool :=
  let p := e.getD j default
  Exact.Interval.RationalTrig.checkCosTurn (turn j) (million p.clo) (million p.chi) &&
    Exact.Interval.RationalTrig.checkSinTurn (turn j) (million p.slo) (million p.shi)
def band (i : Nat) : Bounds := ⟨(i:ℚ)/512,((i:ℚ)+1)/512⟩
def sinUp (e : Array Endpoint) (j : Nat) : ℚ :=
  if j≤512 ∧ 512≤j+1 then 1 else
    max (million (e.getD j default).shi) (million (e.getD (j+1) default).shi)
def cosUp (e : Array Endpoint) (j : Nat) : ℚ := million (e.getD j default).chi
def piHi : ℚ := 3141592654/1000000000
def areaUp (e : Array Endpoint) (v : Bounds) (j : Nat) : ℚ :=
  let s := sinUp e j
  let c := cosUp e j
  let a := s*(1+c)
  if c < 1 then min a (v.hi^2*s/(1-c)) else a
def cellOK (e : Array Endpoint) (v : Bounds) (cap : ℚ) (j : Nat) : Bool :=
  decide (sinUp e j<v.lo ∨ (3/5:ℚ)*piHi*((j:ℚ)+1)/1024+areaUp e v j≤cap)
def bandOK (e : Array Endpoint) (caps : Array Int) (i : Nat) : Bool :=
  let v := band i
  let cap := million (caps.getD i 0)
  (List.range 1024).all (cellOK e v cap) && checkTree v cap 35 ⟨0,1⟩ ⟨0,q0⟩

noncomputable section
def ang (j : Nat) : ℝ := 2*Real.pi*(turn j:ℝ)

private theorem exists_band (N : Nat) {x : ℝ} (h : 0≤x) (hN : x<N) :
    ∃ j<N,(j:ℝ)≤x ∧ x≤j+1 := by
  induction N with
  | zero => norm_num at hN; linarith
  | succ n ih =>
    by_cases left : x<(n:ℝ)
    · obtain ⟨j,hj,hh⟩ := ih left
      exact ⟨j,by omega,hh⟩
    · exact ⟨n,Nat.lt_succ_self n,le_of_not_gt left,by exact_mod_cast hN.le⟩

private theorem ang_eq (i : Nat) : ang i=Real.pi*i/1024 := by
  dsimp [ang,turn]; push_cast; ring

private theorem angle_band {θ : ℝ} (hθ : 0<θ) (hp : θ<Real.pi) :
    ∃ j<1024, ang j≤θ ∧ θ≤ang (j+1) := by
  let x := 1024*θ/Real.pi
  have pos : 0≤x := by dsimp [x]; positivity
  have bound : x<1024 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith only [hp])
  obtain ⟨j,hj,lo,hi⟩ := exists_band 1024 pos bound
  dsimp [x] at lo hi
  have a := (le_div_iff₀ Real.pi_pos).mp lo
  have b := (div_le_iff₀ Real.pi_pos).mp hi
  refine ⟨j,hj,?_,?_⟩ <;> rw [ang_eq] <;> push_cast <;> nlinarith only [a,b]

private theorem ends_sound {e : Array Endpoint} (he : (List.range 1025).all (endCheck e)=true)
    {j : Nat} (hj : j<1025) :
    Real.cos (ang j)≤(cosUp e j:ℝ) ∧ Real.sin (ang j)≤(million (e.getD j default).shi:ℝ) := by
  have h := List.all_eq_true.mp he j (List.mem_range.mpr hj)
  obtain ⟨c,s⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ c).2,(Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ s).2⟩

private theorem trig_upper {e : Array Endpoint} (he : (List.range 1025).all (endCheck e)=true)
    {θ : ℝ} (ht : 0≤θ) (hp : θ≤Real.pi) {j : Nat} (hj : j<1024)
    (lo : ang j≤θ) (hi : θ≤ang (j+1)) :
    Real.sin θ≤(sinUp e j:ℝ) ∧ Real.cos θ≤(cosUp e j:ℝ) := by
  have a := ends_sound he (show j<1025 by omega)
  have b := ends_sound he (show j+1<1025 by omega)
  have lo0 : 0≤ang j := by rw [ang_eq]; positivity
  have hiπ : ang (j+1)≤Real.pi := by
    rw [ang_eq]; have z : ((j+1:ℕ):ℝ)≤1024 := by exact_mod_cast (show j+1≤1024 by omega)
    nlinarith only [mul_le_mul_of_nonneg_left z Real.pi_pos.le]
  refine ⟨?_,(Real.cos_le_cos_of_nonneg_of_le_pi lo0 hp lo).trans a.1⟩
  unfold sinUp
  split
  · simpa using Real.sin_le_one θ
  · rename_i side
    push_cast
    by_cases up : j+1≤512
    · have hh : ang (j+1)≤Real.pi/2 := by
        rw [ang_eq]; have m : ((j+1:ℕ):ℝ)≤512 := by exact_mod_cast up
        nlinarith only [mul_le_mul_of_nonneg_left m Real.pi_pos.le]
      exact ((Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hh hi).trans b.2).trans
        (le_max_right _ _)
    · have down : 512≤j := by omega
      have hh : Real.pi/2≤ang j := by
        rw [ang_eq]; have m : (512:ℝ)≤j := by exact_mod_cast down
        nlinarith only [mul_le_mul_of_nonneg_left m Real.pi_pos.le]
      have comp := Real.sin_le_sin_of_le_of_le_pi_div_two
        (show -(Real.pi/2)≤Real.pi-θ by linarith [Real.pi_pos])
        (show Real.pi-ang j≤Real.pi/2 by linarith) (sub_le_sub_left lo Real.pi)
      simp only [Real.sin_pi_sub] at comp
      exact (comp.trans a.2).trans (le_max_left _ _)

private theorem face_cap {e : Array Endpoint} (he : (List.range 1025).all (endCheck e)=true)
    {v A θ : ℝ} {i : Nat} {cap : ℚ} (V : Contains (band i) v) (hp : 0<θ) (hπ : θ<Real.pi)
    (v0 : 0≤v) (A0 : 0≤A) (vh : v≤Real.sin θ) (hA : A≤Real.sin θ*(1+Real.cos θ))
    (hc : A*(1-Real.cos θ)≤v^2*Real.sin θ)
    (ok : (List.range 1024).all (cellOK e (band i) cap)=true) : A+(3/5)*θ ≤ (cap:ℝ) := by
  obtain ⟨j,hj,lo,hi⟩ := angle_band hp hπ
  have ⟨hs,hcos⟩ := trig_upper he hp.le hπ.le hj lo hi
  have hn := Real.sin_nonneg_of_nonneg_of_le_pi hp.le hπ.le
  have upper := mul_le_mul hs (add_le_add (le_refl (1 : ℝ)) hcos)
    (show 0≤1+Real.cos θ by linarith [Real.neg_one_le_cos θ]) (hn.trans hs)
  have hapi : A ≤ (areaUp e (band i) j:ℝ) := by
    dsimp only [areaUp]; split
    · rename_i c
      push_cast
      refine le_min (hA.trans upper) ?_
      have dp : 0<(1:ℝ)-(cosUp e j:ℝ) := by exact_mod_cast sub_pos.mpr c
      apply (le_div_iff₀ dp).mpr
      have L := mul_le_mul_of_nonneg_left (sub_le_sub_left hcos 1) A0
      have R := mul_le_mul (pow_le_pow_left₀ v0 V.2 2) hs hn (sq_nonneg ((band i).hi:ℝ))
      nlinarith only [L,R,hc]
    · push_cast; exact hA.trans upper
  have key := of_decide_eq_true (List.all_eq_true.mp ok j (List.mem_range.mpr hj))
  rcases key with neg|pos
  · have ne : (sinUp e j:ℝ)<((band i).lo:ℝ) := by exact_mod_cast neg
    linarith only [V.1,vh,hs,ne]
  · have p : Real.pi≤(piHi:ℝ) := by
      have := Real.pi_lt_d20; norm_num [piHi] at *; linarith
    rw [ang_eq] at hi
    have k := mul_le_mul_of_nonneg_right p (show 0≤((j+1:ℕ):ℝ) by positivity)
    have ph : (3/5:ℝ)*(piHi:ℝ)*((j:ℝ)+1)/1024+(areaUp e (band i) j:ℝ)≤(cap:ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr pos
      push_cast at h
      exact h
    push_cast at hi k
    nlinarith only [hi,k,hapi,ph]

/-- All three supports for the real switch. For the third support the
opposite angle and area can belong to any true incident triangle. -/
theorem grid_sound {e : Array Endpoint} {caps : Array Int}
    (he : (List.range 1025).all (endCheck e)=true)
    (hb : ∀ i<512,bandOK e caps i=true) {a b : Point} (F : Frame (q0:ℝ) a b) :
    (shortIntercept:ℝ)≤cross a b/2-(shortCost:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value a b ∧
    (longIntercept:ℝ)≤cross a b/2-(longCost:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value a b ∧
    ∀ A θ : ℝ, 0<θ → θ<Real.pi → 0≤A → F.v≤Real.sin θ → A≤Real.sin θ*(1+Real.cos θ) →
      A*(1-Real.cos θ)≤F.v^2*Real.sin θ →
      (directIntercept:ℝ)≤cross a b/2-(directCost:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value a b-A-(3/5)*θ := by
  have v1 : F.v<1 := by
    by_contra! m
    have s := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) m 2
    nlinarith only [s,F.ball,sq_pos_of_pos F.t_pos]
  have t1 : F.t≤1 := by
    by_contra! m
    nlinarith only [mul_pos (sub_pos.mpr m) (by linarith [F.t_pos] : 0<F.t+1),F.ball,sq_nonneg F.v]
  obtain ⟨i,hi,lo,up⟩ := exists_band 512 (x:=512*F.v) (mul_nonneg (by norm_num) F.v_pos.le) (by norm_num; linarith)
  have V : Contains (band i) F.v := by
    dsimp [Contains,band]; push_cast; constructor <;> linarith
  have ok := hb i hi
  unfold bandOK at ok
  obtain ⟨c, k⟩ := Bool.and_eq_true_iff.mp ok
  have T : Contains (⟨0,1⟩:Bounds) F.t := by simpa [Contains] using And.intro F.t_pos.le t1
  have H : Contains (⟨0,q0⟩:Bounds) F.h := by
    exact ⟨by simpa using F.h_pos.le,by linarith only [F.maximum,F.t_pos]⟩
  have pr := checkTree_sound F V 35 T H k
  rw [F.cross_eq,signed_value F]
  refine ⟨by linarith only [pr.short],by linarith only [pr.long],?_⟩
  intro A θ hθ hπ A0 vS aS ac
  have f := face_cap he V hθ hπ F.v_pos.le A0 vS aS ac c
  linarith only [pr.direct,f]

end
end DiskCovering.N24.Lower.B14.M23Edge
