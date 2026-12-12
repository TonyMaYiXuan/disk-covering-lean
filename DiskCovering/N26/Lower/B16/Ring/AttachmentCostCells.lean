module

public import DiskCovering.N26.Lower.B16.Ring.AttachmentCostModel

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentCosts
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)

open DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentDomain DiskCovering.N26.Lower.Residual.Star DiskCovering.Exact.Interval DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Circle.HarmonicCircleMass
open DiskCovering.N26.Lower.Residual.Star.Envelope (Association Table testUp testUp_sound radiusCap radiusCap_sound endpointUp endpointUp_sound smallTree smallTree_sound Q)
noncomputable section

def phiList (cs : List (Nat × Nat)) (t : Bounds) : ℚ :=
  (cs.map (fun q => (q.2:ℚ)*testUp ((q.1:ℚ)/40) t)).sum

def ownUp (p : Prices) (o : Bounds) : ℚ := (p.outer:ℚ)*testUp Q o + phiList p.circles o

def measuresOK (cs : List (Nat × Nat)) : Bool := cs.all (fun q => decide (40<q.1))

private theorem phi_list_sound (cs : List (Nat × Nat)) (good : measuresOK cs=true)
    {t : Bounds} {z : ℝ} (pos : 0<t.lo) (hz : Contains t z) :
    (cs.map (fun q => (q.2:ℝ)*testAperture ((q.1:ℝ)/40) z)).sum ≤ (phiList cs t:ℝ) := by
  induction cs with
  | nil => simp [phiList]
  | cons q tail ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp good
    have hq : 40<q.1 := of_decide_eq_true first
    have qr : (40:ℚ)<q.1 := by exact_mod_cast hq
    have upper := testUp_sound (R:=(q.1:ℚ)/40) (by linarith only [qr]) pos hz
    simp only [phiList,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
    apply add_le_add _ (ih rest)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using upper

theorem phi_sound (p : Prices) (good : measuresOK p.circles=true)
    {t : Bounds} {z : ℝ} (pos : 0<t.lo) (hz : Contains t z) :
    circleCost p z≤(phiList p.circles t:ℝ) := phi_list_sound _ good pos hz

theorem own_sound (p : Prices) (good : measuresOK p.circles=true)
    {t : Bounds} {z : ℝ} (pos : 0<t.lo) (hz : Contains t z) :
    ownerCost p z≤(ownUp p t:ℝ) := by
  have q : (Q:ℝ)=1/workingUpper := by norm_num [Q,workingUpper]
  unfold ownerCost ownUp
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left (q ▸ testUp_sound (R:=Q) (by norm_num [Q]) pos hz)
    (Nat.cast_nonneg _)) (phi_sound p good pos hz)

structure Charges where
  single : Nat
  double : Nat
  unused : Nat
  deriving Inhabited

def cell (p : Prices) (s : Charges) (t : Bounds) (v l h : ℚ) : Bool :=
  let o : Bounds := ⟨l,h⟩
  let e := endpointUp o t
  let sh := phiList p.circles t + p.star*v
  let own := ownUp p o
  decide (t.hi<l-2 ∨ (2<l ∧ 1<t.lo ∧
    1000000*e+sh+own≤s.single ∧
    (1000000-(p.mix:ℚ))*e+(p.mix:ℚ)/2*radiusCap (l/2)+sh+own/2≤s.double))

def checkT (p : Prices) (s : Charges) (xl xh : ℚ) (t : Bounds) (v : Nat) : Bool :=
  let v' : ℚ := v/1000000
  (decide (2+xh<t.lo) || DiskCovering.N26.Lower.Residual.Star.Six.starCheck p.linear p.quadratic xl xh t v') &&
    smallTree (cell p s t v') 21 (326/100) (427/100)

private theorem repeated_cap {l : ℚ} {O : ℝ} (p : 2<l) (lo : (l:ℝ)≤O) :
    Real.arcsin (2/O)≤(radiusCap (l/2):ℝ) := by
  have h : (2:ℝ)<l := by exact_mod_cast p
  have e := radiusCap_sound (r:=l/2) (by linarith)
  have hO : 0<O := by linarith
  have : 2/O≤1/((l:ℝ)/2) := (div_le_div_iff₀ hO (by linarith)).mpr (by linarith only [lo])
  exact (Real.arcsin_le_arcsin this).trans (by simpa only [Rat.cast_div,Rat.cast_ofNat] using e)

theorem checkT_sound (p : Prices) (s : Charges) {xl xh : ℚ} {t : Bounds} {v : Nat}
    (gamma : 0≤p.quadratic) (mix : p.mix≤1000000) (meas : measuresOK p.circles=true)
    (xl0 : 0≤xl) (ok : checkT p s xl xh t v=true) (a : Association) (ht : Contains t a.T)
    (hx : a.X∈Set.Icc (xl:ℝ) (xh:ℝ)) (rep : Bool) :
    associationCost p a rep≤(if rep then (s.double:ℝ) else (s.single:ℝ)) := by
  let v' : ℚ := v/1000000
  obtain ⟨st,ot⟩ := Bool.and_eq_true_iff.mp ok
  have mass : (if a.near then capMass (p.linear:ℝ) (p.quadratic:ℝ) a.T a.S (a.X^2) else 0) ≤ (v':ℝ) := by
    cases hn : a.near with
    | false => simp only [Bool.false_eq_true,ite_false]; dsimp [v']; positivity
    | true =>
      simp only [ite_true]
      rcases Bool.or_eq_true_iff.mp st with outside|inside
      · have bad : 2+xh<t.lo := of_decide_eq_true outside
        have z : 2+(xh:ℝ)<(t.lo:ℝ) := by exact_mod_cast bad
        linarith only [z,(a.bridge hn).2,(abs_le.mp a.projected).2,hx.2,ht.1]
      · exact DiskCovering.N26.Lower.Residual.Star.Six.starCheck_sound gamma xl0 inside a ht hx hn
  apply (smallTree_sound (P:=fun o => o=a.O → associationCost p a rep≤
    (if rep then (s.double:ℝ) else (s.single:ℝ))) ?_ ot
    (by simpa only [Contains,Rat.cast_div,Rat.cast_ofNat,Set.mem_Icc] using a.o_range)) rfl
  intro l h check o ho same
  subst o
  obtain bad|⟨ol,tl,one,two⟩ := of_decide_eq_true check
  · have impossible : (t.hi:ℝ)<(l:ℝ)-2 := by exact_mod_cast bad
    linarith only [impossible,ht.2,ho.1,a.feasible]
  have rho := endpointUp_sound (o:=⟨l,h⟩) ol tl
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right ho.1 1) workingUpper_pos.le).trans a.actual_w)
    (a.actual_t ▸ ht) a.actual_rod
  have shell := phi_sound p meas (by linarith only [tl] : 0<t.lo) ht
  have own := own_sound p meas (by linarith only [ol] : 0<l) ho
  have star := mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg p.star : (0:ℝ)≤p.star)
  dsimp only [v'] at star
  push_cast at star
  cases rep with
  | false =>
    have chk := (Rat.cast_le (K:=ℝ)).mpr one
    push_cast at chk
    simp only [associationCost,Bool.false_eq_true,ite_false]
    linarith only [chk,rho,shell,own,star]
  | true =>
    have chk := (Rat.cast_le (K:=ℝ)).mpr two
    push_cast at chk
    have hm : (p.mix:ℝ)≤1000000 := by exact_mod_cast mix
    have charged := mul_le_mul_of_nonneg_left rho (sub_nonneg.mpr hm)
    have cone := mul_le_mul_of_nonneg_left (repeated_cap ol ho.1) (by positivity : (0:ℝ)≤(p.mix:ℝ)/2)
    simp only [associationCost,ite_true]
    linarith only [chk,charged,cone,shell,own,star]

def evalTree (p : Prices) (s : Charges) (xl xh : ℚ) : Table → ℚ → ℚ → Bool
  | .leaf v,l,h => checkT p s xl xh ⟨l,h⟩ v
  | .split left right,l,h =>
    evalTree p s xl xh left l ((l+h)/2) && evalTree p s xl xh right ((l+h)/2) h

theorem evalTree_sound (p : Prices) (s : Charges) {xl xh : ℚ} (f : Table) {l h : ℚ}
    (gamma : 0≤p.quadratic) (mix : p.mix≤1000000) (meas : measuresOK p.circles=true)
    (xl0 : 0≤xl) (ok : evalTree p s xl xh f l h=true) (a : Association) (ht : Contains ⟨l,h⟩ a.T)
    (hx : a.X∈Set.Icc (xl:ℝ) (xh:ℝ)) (rep : Bool) :
    associationCost p a rep≤(if rep then (s.double:ℝ) else (s.single:ℝ)) := by
  induction f generalizing l h with
  | leaf v => exact checkT_sound p s gamma mix meas xl0 ok a ht hx rep
  | split left right ih jh =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    by_cases side : a.T≤(((l+h)/2:ℚ):ℝ)
    · exact ih hl ⟨ht.1,side⟩
    · exact jh hr ⟨le_of_not_ge side,ht.2⟩

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentCosts
