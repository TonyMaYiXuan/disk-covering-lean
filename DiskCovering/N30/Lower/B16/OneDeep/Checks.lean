module

public import DiskCovering.N30.Lower.B16.OneDeep.Arc
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.B16.OneDeep
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le sqNorm vsmul)
open DiskCovering.N30.Lower.Classification Classification.TenDisk Classification.OneDeep
open scoped Classical

def ceiling (v : Classification.TenDisk.Box) : ℕ := (normCeiling (B15.OneDeep.tripleBox v)).toNat.sqrt+1

def arcTest (H tick : ℕ) : Bool :=
  decide (219806≤tick ∨ (H≤44500 ∧
    9991^2*10000*1000000^2 <
      (45820-H)^2*10000*1000000^2+9958*45820*H*tick^2))

def joint (rate cap g : ℕ) (t : Tree) (v : Classification.TenDisk.Box) : Bool :=
  let inner:=g*upper v t
  decide (inner≤cap) && arcTest (ceiling v) ((cap-inner)*1000000/rate)

def visit (rate cap g : ℕ) (t : Tree) : ℕ→Classification.TenDisk.Box→Bool
  | fuel,v =>
    if normCeiling (B15.OneDeep.tripleBox v)<35820^2 then true
    else if joint rate cap g t v then true
    else match fuel with
      | 0 => false
      | d+1 => visit rate cap g t d v.left && visit rate cap g t d v.right

private theorem ceiling_ge {v : Classification.TenDisk.Box} {c : Point} (hv : v.Mem c) :
    length (vsmul 3 c)≤ceiling v := by
  let N:=normCeiling (B15.OneDeep.tripleBox v)
  have bound : sqNorm (vsmul 3 c)≤(N:ℝ):=norm_le_ceiling (B15.OneDeep.triple_mem hv)
  have nt : N≤(N.toNat:ℤ):=by omega
  have hr : (N:ℝ)≤(N.toNat:ℝ):=by exact_mod_cast nt
  have upper : (N.toNat:ℝ)<((ceiling v:ℕ):ℝ)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' N.toNat
  apply length_le_of_sq_le (Nat.cast_nonneg _)
  exact bound.trans (hr.trans upper.le)

theorem arcTest_sound {ρ : ℝ} (M : StrictModel ρ) (o : Fin M.diagram.B) {H tick : ℕ}
    (rad : 45820*length (M.diagram.center (M.diagram.boundary.owner o))≤H)
    (ok : arcTest H tick=true) : M.diagram.halfArc o≤(tick:ℝ)/1000000 := by
  rcases (of_decide_eq_true ok : 219806≤tick ∨ _) with large | ⟨cut,price⟩
  · have cap:=Classification.TwoFanFootprints.half_cap M.diagram (M.diagram.rho_lt.trans radius_lt_upperRadius) o
    have h : (219806:ℝ)≤tick:=by exact_mod_cast large
    linarith only [h,cap]
  · by_cases large : 219806≤tick
    · have cap:=Classification.TwoFanFootprints.half_cap M.diagram (M.diagram.rho_lt.trans radius_lt_upperRadius) o
      have h : (219806:ℝ)≤tick:=by exact_mod_cast large
      linarith only [h,cap]
    have sub : H≤45820:=by omega
    have test : (9991:ℝ)^2*10000*1000000^2 <
      (45820-(H:ℝ))^2*10000*1000000^2+9958*45820*H*(tick:ℝ)^2 := by
      rw [show (45820:ℝ)-(H:ℝ)=((45820-H:ℕ):ℝ) by rw [Nat.cast_sub sub]; norm_num]
      exact_mod_cast (show 9991^2*10000*1000000^2 <
        (45820-H)^2*10000*1000000^2+9958*45820*H*tick^2 from price)
    have upper : (tick:ℝ)≤219806:=by exact_mod_cast (show tick≤219806 by omega)
    apply radial_cap M o rad (by exact_mod_cast cut) (by positivity) (by linarith only [upper])
    linarith only [test]

private theorem joint_sound {ρ : ℝ} (M : StrictModel ρ) (o : Fin M.diagram.B)
    {s : Span} {t : Tree} (sound : Sound s t) {u : ℝ} (hu : s.Mem u)
    {c : Point} {v : Classification.TenDisk.Box} (hv : v.Mem c)
    (rad : length (vsmul 3 c)=45820*length (M.diagram.center (M.diagram.boundary.owner o)))
    {rate cap g : ℕ} (ok : joint rate cap g t v=true) :
    (g*score u c t.rows:ℕ)+ (rate:ℝ)*M.diagram.halfArc o≤(cap:ℝ) := by
  obtain ⟨leCap,ok'⟩:=Bool.and_eq_true_iff.mp ok
  let inner:=g*upper v t
  have budget : inner≤cap:=of_decide_eq_true leCap
  let tick:=(cap-inner)*1000000/rate
  have h:=arcTest_sound M o (rad ▸ ceiling_ge hv : 45820*length (M.diagram.center (M.diagram.boundary.owner o))≤ceiling v) ok'
  have div : tick*rate≤(cap-inner)*1000000:=Nat.div_mul_le_self _ _
  have hr : (tick:ℝ)*rate≤((cap:ℝ)-inner)*1000000 := by
    rw [←Nat.cast_sub budget]
    exact_mod_cast div
  have data : ((g * score u c t.rows : ℕ) : ℝ) ≤ (inner : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left g (sound.bounds v c u hv hu)
  have a : M.diagram.halfArc o≤(tick:ℝ)/1000000:=h
  nlinarith only [data,hr,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg rate)]

theorem visit_sound {ρ : ℝ} (M : StrictModel ρ) (o : Fin M.diagram.B)
    {s : Span} {t : Tree} (sound : Sound s t) {u : ℝ} (hu : s.Mem u)
    {c : Point} (rad : length (vsmul 3 c)=45820*length (M.diagram.center (M.diagram.boundary.owner o)))
    (far : 35820^2≤sqNorm (vsmul 3 c))
    {rate cap g d : ℕ} {v : Classification.TenDisk.Box} (hv : v.Mem c) (ok : visit rate cap g t d v=true) :
    (g*score u c t.rows:ℕ)+(rate:ℝ)*M.diagram.halfArc o≤(cap:ℝ) := by
  have keep {v : Classification.TenDisk.Box} (hv : v.Mem c) : ¬ normCeiling (B15.OneDeep.tripleBox v)<35820^2 := by
    exact not_lt.mpr (by exact_mod_cast far.trans (norm_le_ceiling (B15.OneDeep.triple_mem hv)))
  induction d generalizing v with
  | zero =>
    simp only [visit, ite_eq_right (keep hv)] at ok
    split at ok
    next pass => exact joint_sound M o sound hu hv rad pass
    next => cases ok
  | succ d ih =>
    simp only [visit,ite_eq_right (keep hv)] at ok
    split at ok
    next pass => exact joint_sound M o sound hu hv rad pass
    next =>
      rcases Classification.TenDisk.Box.split hv with ha|hb
      · exact ih ha (Bool.and_eq_true_iff.mp ok).1
      · exact ih hb (Bool.and_eq_true_iff.mp ok).2

def tree (s : Span) (r : Ring) : Tree := build s (ringProbe Classification.OneDeep.Directions.points r) 11 0
attribute [irreducible] tree

theorem tree_sound (s : Span) (r : Ring) : Sound s (tree s r) := by
  unfold tree
  exact build_sound _ _ _ _

def fees (a b c : ℕ) : Fin 3→ℕ := ![a,b,c]

structure Profile where
  span : Span
  inner : Tree
  sound : Sound span inner
  valid : inner.rows.all (B15.OneDeep.insidePrimary span)=true
  rate : ℕ
  free : ℕ
  one : ℕ
  two : ℕ
  cut0 : 219806*rate≤1000000*free
  cut1 : visit rate one 1 inner 34 B15.OneDeep.world=true
  cut2 : visit rate two 2 inner 34 B15.OneDeep.world=true
  total : ∀ u v : Fin 17,u.val+2*v.val≤13 →
    ((16-u.val-v.val)*free+u.val*one+v.val*two)*10000000 <
    (2*mass inner.rows)*10000000+rate*31415926

end DiskCovering.N30.Lower.B16.OneDeep
