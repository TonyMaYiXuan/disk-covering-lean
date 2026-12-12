module

public import DiskCovering.N29.Lower.B17.K10.SecondRegular
public import DiskCovering.Geometry.Basic.SignedAnglePath
meta import DiskCovering.N29.Lower.B17.K10.SecondRegular
meta import DiskCovering.Geometry.Basic.SignedAnglePath

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (Rotation cross dot length length_sq sqDist_pos sqNorm sqNorm_pos vadd vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient orient_cyclic)
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SecondFrontier
open scoped BigOperators Classical
noncomputable section

theorem crossed_circle (p q r s : Point) (R : ℝ) (hp : sqNorm p=R) (hq : sqNorm q=R) (hr : sqNorm r=R) (hs : sqNorm s=R) :
    orient p q r*orient p q s*sqDist r s=orient r s p*orient r s q*sqDist p q := by
  dsimp [orient,cross,vsub,sqDist,sqNorm] at *
  linear_combination (-p.1*q.1*r.2^2 + 2*p.1*q.1*r.2*s.2 - p.1*q.1*s.2^2 + p.1*q.2*r.1*r.2 - p.1*q.2*r.1*s.2 - p.1*q.2*r.2*s.1 + p.1*q.2*s.1*s.2 - p.1*r.1*r.2*s.2 + p.1*r.1*s.2^2 + p.1*r.2^2*s.1 - p.1*r.2*s.1*s.2 + p.2*q.1*r.1*r.2 - p.2*q.1*r.1*s.2 - p.2*q.1*r.2*s.1 + p.2*q.1*s.1*s.2 - p.2*q.2*r.1^2 + 2*p.2*q.2*r.1*s.1 - p.2*q.2*s.1^2 + p.2*r.1^2*s.2 - p.2*r.1*r.2*s.1 - p.2*r.1*s.1*s.2 + p.2*r.2*s.1^2 + q.1^2*r.1^2 - 2*q.1^2*r.1*s.1 + q.1^2*r.2^2 - 2*q.1^2*r.2*s.2 + q.1^2*s.1^2 + q.1^2*s.2^2 - 2*q.1*q.2*r.1*r.2 + 2*q.1*q.2*r.1*s.2 + 2*q.1*q.2*r.2*s.1 - 2*q.1*q.2*s.1*s.2 - q.1*r.1^3 + q.1*r.1^2*s.1 - q.1*r.1*r.2^2 + q.1*r.1*r.2*s.2 + q.1*r.1*s.1^2 + q.1*r.2*s.1*s.2 - q.1*s.1^3 - q.1*s.1*s.2^2 + 2*q.2^2*r.1^2 - 4*q.2^2*r.1*s.1 + 2*q.2^2*s.1^2 - q.2*r.1^2*s.2 + q.2*r.1*r.2*s.1 + q.2*r.1*s.1*s.2 - q.2*r.2*s.1^2 + r.1^3*s.1 - 2*r.1^2*s.1^2 - r.1^2*s.2^2 + r.1*r.2^2*s.1 + r.1*s.1^3 + r.1*s.1*s.2^2 - r.2^2*s.1^2) * hp + (2*R*r.1^2 - 4*R*r.1*s.1 + 2*R*s.1^2 - p.1^2*r.1^2 + 2*p.1^2*r.1*s.1 + p.1^2*r.2^2 - 2*p.1^2*r.2*s.2 - p.1^2*s.1^2 + p.1^2*s.2^2 - 2*p.1*p.2*r.1*r.2 + 2*p.1*p.2*r.1*s.2 + 2*p.1*p.2*r.2*s.1 - 2*p.1*p.2*s.1*s.2 - p.1*q.1*r.2^2 + 2*p.1*q.1*r.2*s.2 - p.1*q.1*s.2^2 + p.1*q.2*r.1*r.2 - p.1*q.2*r.1*s.2 - p.1*q.2*r.2*s.1 + p.1*q.2*s.1*s.2 - p.1*r.1^3 + p.1*r.1^2*s.1 - p.1*r.1*r.2^2 + p.1*r.1*r.2*s.2 + p.1*r.1*s.1^2 + p.1*r.2*s.1*s.2 - p.1*s.1^3 - p.1*s.1*s.2^2 + p.2*q.1*r.1*r.2 - p.2*q.1*r.1*s.2 - p.2*q.1*r.2*s.1 + p.2*q.1*s.1*s.2 - p.2*q.2*r.1^2 + 2*p.2*q.2*r.1*s.1 - p.2*q.2*s.1^2 - p.2*r.1^2*s.2 + p.2*r.1*r.2*s.1 + p.2*r.1*s.1*s.2 - p.2*r.2*s.1^2 - q.1*r.1*r.2*s.2 + q.1*r.1*s.2^2 + q.1*r.2^2*s.1 - q.1*r.2*s.1*s.2 + q.2*r.1^2*s.2 - q.2*r.1*r.2*s.1 - q.2*r.1*s.1*s.2 + q.2*r.2*s.1^2 + r.1^3*s.1 - 2*r.1^2*s.1^2 - r.1^2*s.2^2 + r.1*r.2^2*s.1 + r.1*s.1^3 + r.1*s.1*s.2^2 - r.2^2*s.1^2) * hq + (R*p.1^2 - 2*R*p.1*q.1 - R*p.1*r.1 + R*p.1*s.1 + R*q.1^2 - R*q.1*r.1 + R*q.1*s.1 + 2*R*r.1*s.1 - 2*R*s.1^2 + p.1^2*q.1*r.1 - p.1^2*q.1*s.1 - p.1^2*q.2*r.2 + p.1^2*q.2*s.2 - p.1^2*r.1*s.1 + p.1^2*r.2*s.2 - 2*p.1^2*s.2^2 + p.1*p.2*q.1*r.2 - p.1*p.2*q.1*s.2 + p.1*p.2*q.2*r.1 - p.1*p.2*q.2*s.1 - p.1*p.2*r.1*s.2 - p.1*p.2*r.2*s.1 + 2*p.1*p.2*s.1*s.2 + p.1*q.1^2*r.1 - p.1*q.1^2*s.1 + p.1*q.1*q.2*r.2 - p.1*q.1*q.2*s.2 - 2*p.1*q.1*r.2*s.2 + 2*p.1*q.1*s.1^2 + 4*p.1*q.1*s.2^2 + p.1*q.2*r.1*s.2 + p.1*q.2*r.2*s.1 - 2*p.1*q.2*s.1*s.2 - p.2*q.1^2*r.2 + p.2*q.1^2*s.2 + p.2*q.1*q.2*r.1 - p.2*q.1*q.2*s.1 + p.2*q.1*r.1*s.2 + p.2*q.1*r.2*s.1 - 2*p.2*q.1*s.1*s.2 - 2*p.2*q.2*r.1*s.1 + 2*p.2*q.2*s.1^2 - q.1^2*r.1*s.1 + q.1^2*r.2*s.2 - 2*q.1^2*s.2^2 - q.1*q.2*r.1*s.2 - q.1*q.2*r.2*s.1 + 2*q.1*q.2*s.1*s.2) * hr + (-R*p.1^2 + 2*R*p.1*q.1 + R*p.1*r.1 - R*p.1*s.1 - R*q.1^2 + R*q.1*r.1 - R*q.1*s.1 - 2*R*r.1^2 + 2*R*r.1*s.1 - p.1^2*q.1*r.1 + p.1^2*q.1*s.1 + p.1^2*q.2*r.2 - p.1^2*q.2*s.2 + 2*p.1^2*r.1^2 - p.1^2*r.1*s.1 + p.1^2*r.2*s.2 - p.1*p.2*q.1*r.2 + p.1*p.2*q.1*s.2 - p.1*p.2*q.2*r.1 + p.1*p.2*q.2*s.1 + 2*p.1*p.2*r.1*r.2 - p.1*p.2*r.1*s.2 - p.1*p.2*r.2*s.1 - p.1*q.1^2*r.1 + p.1*q.1^2*s.1 - p.1*q.1*q.2*r.2 + p.1*q.1*q.2*s.2 - 2*p.1*q.1*r.1^2 - 2*p.1*q.1*r.2*s.2 - 2*p.1*q.2*r.1*r.2 + p.1*q.2*r.1*s.2 + p.1*q.2*r.2*s.1 + p.2*q.1^2*r.2 - p.2*q.1^2*s.2 - p.2*q.1*q.2*r.1 + p.2*q.1*q.2*s.1 - 2*p.2*q.1*r.1*r.2 + p.2*q.1*r.1*s.2 + p.2*q.1*r.2*s.1 + 2*p.2*q.2*r.1^2 - 2*p.2*q.2*r.1*s.1 + 2*q.1^2*r.1^2 - q.1^2*r.1*s.1 + q.1^2*r.2*s.2 + 2*q.1*q.2*r.1*r.2 - q.1*q.2*r.1*s.2 - q.1*q.2*r.2*s.1) * hs

theorem chord_side (p q x : Point) (R : ℝ) (hp : sqNorm p=R) (hq : sqNorm q=R) :
    orient p q x*cross p q=(R-dot p q)*(R+dot p q-dot (vadd p q) x) := by
  dsimp [orient,cross,vsub,dot,vadd,sqNorm] at *
  linear_combination (q.1^2 - q.1*x.1 + q.2^2 - q.2*x.2) * hp + (R - p.1*x.1 - p.2*x.2) * hq

theorem opposite_impossible {a b p q r s : Point} {R : ℝ}
    (ab : a≠b) (pq : p≠q) (rs : r≠s) (hp : sqNorm p=R) (hq : sqNorm q=R) (hr : sqNorm r=R) (hs : sqNorm s=R)
    (wp : sqDist p a≤sqDist p b) (wq : sqDist q a≤sqDist q b)
    (wr : sqDist r b≤sqDist r a) (ws : sqDist s b≤sqDist s a)
    (pos : 0<orient p q r) (neg : orient p q s<0) : False := by
  have dpos {u v : Point} (ne : u≠v) : 0<sqDist u v:=sqDist_pos ne
  have identity:=crossed_circle p q r s R hp hq hr hs
  have negProd : (orient r s p*orient r s q)*sqDist p q<0:=identity ▸
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg pos neg) (dpos rs)
  have nn : orient r s p*orient r s q<0:=lt_of_not_ge fun h=>negProd.not_ge (mul_nonneg h (dpos pq).le)
  have det : orient p q r-orient p q s=orient r s q-orient r s p:=by dsimp [orient,vsub,cross];ring
  rcases mul_neg_iff.mp nn with h|h
  · exfalso;linarith only [h.1,h.2,pos,neg,det]
  · exact no_alternation ab wp wq wr ws pos neg h.1 h.2

def blocks (m : Nat) := ∀ (i : Fin m) (s : Fin m→Bool),
  (∀ j,j≠i→j≠finRotate m i→finRotate m j≠i→finRotate m j≠finRotate m i→s j=s (finRotate m j)) →
  ∀ j k,j≠i→j≠finRotate m i→k≠i→k≠finRotate m i→s j=s k
instance (m : Nat) : Decidable (blocks m):=by unfold blocks;infer_instance
def circuit (m : Nat) :=
  (∀ i : Fin m,finRotate m i≠i ∧ finRotate m (finRotate m i)≠i) ∧
  (∀ s : Fin m→Bool,(∀ i,s i=s (finRotate m i)) → ∀ i j,s i=s j)
instance (m : Nat) : Decidable (circuit m):=by unfold circuit;infer_instance

theorem connected_minus_edge {m : Nat} (lo : 5≤m) (hi : m≤10) : blocks m ∧ circuit m := by
  have hstep : ∀ (x : Fin m), (finRotate m x).val = (x.val + 1) % m := by
    interval_cases m <;> decide
  have hmod : ∀ (a b : Nat), a < m → b < m → (a + b) % m = if a + b < m then a + b else a + b - m := by
    intro a b ha hb
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have hrot_ne : ∀ (i : Fin m), finRotate m i ≠ i ∧ finRotate m (finRotate m i) ≠ i := by
    intro i
    have h1 := hstep i
    have h2 := hstep (finRotate m i)
    rw [hmod i.val 1 i.isLt (by omega)] at h1
    rw [hmod (finRotate m i).val 1 (finRotate m i).isLt (by omega)] at h2
    constructor <;> intro heq <;> have hv := congrArg Fin.val heq <;> split_ifs at h1 h2 <;> omega
  have hval : ∀ (d : Nat) (x : Fin m), ((finRotate m)^[d] x).val = (x.val + d) % m := by
    intro d
    induction d with
    | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
    | succ d ih =>
      intro x
      rw [Function.iterate_succ_apply', hstep, ih]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hcirc : circuit m := by
    refine ⟨hrot_ne, fun s hs i j => ?_⟩
    have hind : ∀ (d : Nat) (x : Fin m), s x = s ((finRotate m)^[d] x) := by
      intro d
      induction d with
      | zero => intro x; rfl
      | succ d ih => intro x; rw [Function.iterate_succ_apply', ← hs]; exact ih x
    let d := (j.val + m - i.val) % m
    have heq : (finRotate m)^[d] i = j := by
      apply Fin.ext
      rw [hval]
      have h1 : (i.val + d) % m = (i.val + (j.val + m - i.val)) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : i.val + (j.val + m - i.val) = j.val + m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rw [← heq]
    exact hind d i
  have hblk : blocks m := by
    intro i s hs j k hji hji1 hki hki1
    have hneq : ∀ (d : Nat), 2 ≤ d → d < m → (finRotate m)^[d] i ≠ i ∧ (finRotate m)^[d] i ≠ finRotate m i := by
      intro d hd hdm
      have hv := hval d i
      have h1 := hstep i
      rw [hmod i.val d i.isLt hdm] at hv
      rw [hmod i.val 1 i.isLt (by omega)] at h1
      constructor <;> intro h <;> have h' := congrArg Fin.val h <;> split_ifs at hv h1 <;> omega
    have hpath : ∀ (d : Nat), 2 ≤ d → d < m → s ((finRotate m)^[2] i) = s ((finRotate m)^[d] i) := by
      intro d hd hdm
      induction d with
      | zero => omega
      | succ d ih =>
        by_cases hd2 : d = 1
        · subst hd2; rfl
        · have hd' : 2 ≤ d := by omega
          rw [ih hd' (by omega), Function.iterate_succ_apply']
          have ⟨ha, hb⟩ := hneq d hd' (by omega)
          have ⟨hc, hd_⟩ := hneq (d + 1) (by omega) hdm
          rw [Function.iterate_succ_apply'] at hc hd_
          exact hs _ ha hb hc hd_
    have hreach : ∀ (x : Fin m), x ≠ i → x ≠ finRotate m i → s ((finRotate m)^[2] i) = s x := by
      intro x hxi hxi1
      let d := (x.val + m - i.val) % m
      have hdm : d < m := Nat.mod_lt _ (by omega)
      have heq : (finRotate m)^[d] i = x := by
        apply Fin.ext
        rw [hval]
        have h1 : (i.val + d) % m = (i.val + (x.val + m - i.val)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        have h2 : i.val + (x.val + m - i.val) = x.val + m := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      have hd0 : d ≠ 0 := by
        intro hd0; rw [hd0] at heq; exact hxi heq.symm
      have hd1 : d ≠ 1 := by
        intro hd1; rw [hd1] at heq; exact hxi1 heq.symm
      rw [← heq]
      exact hpath d (by omega) hdm
    exact (hreach j hji hji1).symm.trans (hreach k hki hki1)
  exact ⟨hblk, hcirc⟩

theorem exchange_halves {ι : Type*} [Fintype ι] (P : ι→Point) (t : Equiv.Perm ι) {w : Point}
    (h : ∀ i,0<dot w (P i)) : (∑ i,Geometry.Basic.SignedAngle.turn (P i) (P (t i)))=0 := by
  let Y:=fun i=>Geometry.Basic.SignedAngle.axisPhase ((Geometry.Basic.Rotation.align w (Geometry.Basic.SignedAngle.norm_pos_of_dot_pos (h i))).apply (P i))
  have eh (i) : Geometry.Basic.SignedAngle.value (P i) (P (t i))=Y (t i)-Y i:=Geometry.Basic.SignedAngle.value_eq_halfPlane_sub (h i) (h (t i))
  simp only [Geometry.Basic.SignedAngle.turn,eh,←Finset.sum_div,Finset.sum_sub_distrib,Equiv.sum_comp t,sub_self,zero_div]

variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {F : Frame D S} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover} {R : Realized F C}

theorem chordSite {s : ℝ} (P : AtRadius R s) (j : Fin R.row.walk.length) :
    let site:=shellPoint C (R.row.walk.get j).b
    nearest d site (P.point j) ∧ nearest d site (P.point (finRotate R.row.walk.length j)) ∧
    sqDist (P.point j) (rho d site)≤(B17Unit22.DeepCircle.Q*r)^2 ∧
    sqDist (P.point (finRotate R.row.walk.length j)) (rho d site)≤(B17Unit22.DeepCircle.Q*r)^2 := by
  obtain ⟨_,_,_,_,lhs⟩:=P.cut j
  obtain ⟨_,_,_,_,rhs⟩:=P.cut (finRotate R.row.walk.length j)
  have same:=R.next j
  let v:=shellPoint C (R.row.walk.get j).b
  obtain ⟨a,b⟩:=lhs v (by simp [v])
  have atNext : v=shellPoint C (R.row.walk.get (finRotate R.row.walk.length j)).a := congrArg (shellPoint C) same
  obtain ⟨c,e⟩:=rhs v (List.mem_cons.mpr (Or.inl atNext))
  exact ⟨a,c,b,e⟩

theorem regular_wind {s : ℝ} (P : AtRadius R s) (hs : 1<s) (budget : (B17Unit22.DeepCircle.Q*r)^2≤1) :
    |∑ i,Geometry.Basic.SignedAngle.turn (P.point i) (P.point (finRotate R.row.walk.length i))|=1 := by
  let t:=finRotate R.row.walk.length
  let Y:=fun i=>circleSites C (R.row.walk.get i).a
  have far (i): (1:ℝ)<length (P.point i):=by rw [P.length_eq];exact hs
  have A (i) : sqDist (P.point i) (Y i)≤1:=by
    obtain ⟨_,_,_,_,h⟩:=P.cut i;exact (h (shellPoint C (R.row.walk.get i).a) List.mem_cons_self).2.trans budget
  have B (i) : sqDist (P.point i) (Y (t i))≤1:=by
    dsimp only [Y,t];rw [←R.next i];exact (chordSite P i).2.2.1.trans budget
  have chamber:=Geometry.Basic.CyclicCarrierWinding.turn_sum_eq_of_disks t Y P.point (fun _=>1) (by simp) far (by simpa using A) (by simpa using B)
  have edge (i):Y (t i)=circleSites C (R.row.walk.get i).b:=by dsimp only [Y,t];rw [R.next]
  change |∑ i,Geometry.Basic.SignedAngle.turn (P.point i) (P.point (t i))|=1
  rw [chamber];simp_rw [edge];exact border_wind C F R budget

theorem determinant_ne {s : ℝ} (P : AtRadius R s) {i j k : Fin R.row.walk.length}
    (ij : i≠j) (jk : j≠k) (ki : k≠i) : orient (P.point i) (P.point j) (P.point k)≠0 := by
  have circle (j):sqDist (0,0) (P.point j)=s^2:=by
    calc
      _ = sqNorm (P.point j) := by dsimp [sqDist,sqNorm];ring
      _ = length (P.point j)^2 := (length_sq _).symm
      _ = _ := congrArg (fun x : ℝ => x^2) (P.length_eq j)
  intro h
  have u:=radius_product (a:=P.point i) (b:=P.point j) (c:=P.point k) (z:=(0,0)) ⟨(circle i).trans (circle j).symm,(circle i).trans (circle k).symm⟩
  rw [h] at u
  have neg {i j} (d:i≠j) : sqDist (P.point i) (P.point j)≠0:=(sqDist_pos (P.inject.ne d)).ne'
  exact (mul_ne_zero (mul_ne_zero (neg ij) (neg jk)) (neg ki)) (by simpa using u.symm)

theorem common_side {s : ℝ} (P : AtRadius R s) (M : CappedMinimum 29 n r d)
    (i j k : Fin R.row.walk.length) (ji : j≠i) (jn : j≠finRotate _ i) (ki : k≠i) (kn : k≠finRotate _ i) :
    (0<orient (P.point i) (P.point (finRotate _ i)) (P.point j)) ↔
     0<orient (P.point i) (P.point (finRotate _ i)) (P.point k) := by
  let t:=finRotate R.row.walk.length
  let site:=fun i=>shellPoint C (R.row.walk.get i).b
  let a:=fun j=>orient (P.point i) (P.point (t i)) (P.point j)
  obtain ⟨connected,cycle⟩:=connected_minus_edge R.size.1 R.size.2
  have label (u v) (h:site u=site v) : u=v:=by
    have vv:= (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C).injective h
    have shellInj : Function.Injective Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex:=by decide
    have right:=shellInj vv
    rw [R.next,R.next] at right
    have eq : (R.row.walk.map Step.a)[(t u).val]'(by rw [List.length_map]; exact (t u).isLt) =
        (R.row.walk.map Step.a)[(t v).val]'(by rw [List.length_map]; exact (t v).isLt) := by
      rw [List.getElem_map,List.getElem_map]
      exact right
    exact t.injective (Fin.ext (R.simple.getElem_inj_iff.mp eq))
  have sq (j):sqNorm (P.point j)=s^2:=by rw [←length_sq,P.length_eq]
  have no (u v : Fin R.row.walk.length) (distinct : site i≠site u)
      (nearV : nearest d (site u) (P.point v)) (nearU : nearest d (site u) (P.point u))
      (positive : 0<a u) (negative : a v<0) : False :=
    opposite_impossible ((sites_injective M).ne distinct) (P.inject.ne (cycle.1 i).1.symm)
      (P.inject.ne (by intro eq;rw [eq] at positive;exact (not_lt_of_ge positive.le) negative))
      (sq i) (sq (t i)) (sq u) (sq v) ((chordSite P i).1 _) ((chordSite P i).2.1 _)
      (nearU _) (nearV _) positive negative
  have localSide (u) (ui : u≠i) (un : u≠t i) (vi : t u≠i) (vn : t u≠t i) :
      decide (0<a u)=decide (0<a (t u)):=by
    have du:=determinant_ne P (cycle.1 i).1.symm un.symm ui
    have dv:=determinant_ne P (cycle.1 i).1.symm vn.symm vi
    have ne : site i≠site u:=fun e=>ui (label i u e).symm
    by_cases l : 0<a u <;> by_cases r : 0<a (t u)
    · simp [l,r]
    · exact (no u (t u) ne (chordSite P u).2.1 (chordSite P u).1 l (lt_of_le_of_ne (le_of_not_gt r) dv)).elim
    · have fail:=opposite_impossible ((sites_injective M).ne ne) (P.inject.ne (cycle.1 i).1.symm)
        (P.inject.ne (cycle.1 u).1) (sq i) (sq (t i)) (sq (t u)) (sq u)
        ((chordSite P i).1 _) ((chordSite P i).2.1 _) ((chordSite P u).2.1 _) ((chordSite P u).1 _)
        r (lt_of_le_of_ne (le_of_not_gt l) du)
      exact fail.elim
    · simp [l,r]
  have eq:=connected i (fun l=>decide (0<a l)) localSide j k ji jn ki kn
  exact decide_eq_decide.mp eq

theorem orientation_product {s : ℝ} (P : AtRadius R s) (M : CappedMinimum 29 n r d)
    (hs : 1<s) (budget : (B17Unit22.DeepCircle.Q*r)^2≤1) (i k : Fin R.row.walk.length)
    (ki : k≠i) (kn : k≠finRotate _ i) :
    0<orient (P.point i) (P.point (finRotate _ i)) (P.point k)*cross (P.point i) (P.point (finRotate _ i)) := by
  let t:=finRotate R.row.walk.length
  let p:=P.point i;let q:=P.point (t i)
  let a:=fun j=>orient p q (P.point j)
  let b:=cross p q
  let mid:=vadd p q
  let S:=s^2
  have sq (j) : sqNorm (P.point j)=S:=by rw [←length_sq,P.length_eq]
  have ij:=(connected_minus_edge R.size.1 R.size.2).2.1 i
  have pq : p≠q:=P.inject.ne ij.1.symm
  have dist : 0<sqDist p q:=sqDist_pos pq
  have di : sqDist p q=sqNorm p+sqNorm q-2*dot p q:=by dsimp [sqDist,sqNorm,dot];ring
  have normP : sqNorm p=S:=sq i
  have normQ : sqNorm q=S:=sq _
  have coefficient : 0<S-dot p q:=by linarith only [di,normP,normQ,dist]
  let witness:=circleSites C (R.row.walk.get i).b
  have diskP : sqDist witness p≤(1:ℝ)^2:=by rw [sqDist_swap,one_pow];exact (chordSite P i).2.2.1.trans budget
  have diskQ : sqDist witness q≤(1:ℝ)^2:=by rw [sqDist_swap,one_pow];exact (chordSite P i).2.2.2.trans budget
  have lp : 1<length p:=by dsimp [p];rw [P.length_eq];exact hs
  have lq : 1<length q:=by dsimp [q];rw [P.length_eq];exact hs
  have dp:=Geometry.Basic.SignedAngle.dot_pos_of_common_disk zero_le_one lp diskP
  have dq:=Geometry.Basic.SignedAngle.dot_pos_of_common_disk zero_le_one lq diskQ
  have mid' : mid≠(0,0):=by
    intro zero
    have z:dot witness mid=dot witness p+dot witness q:=by dsimp [mid,dot,vadd];ring
    rw [zero] at z
    have ss : dot witness (0,0)=0:=by simp [dot]
    linarith only [ss,z,dp,dq]
  have sm:sqNorm mid=sqNorm p+sqNorm q+2*dot p q:=by dsimp [mid,vadd,sqNorm,dot];ring
  have pos : 0<S+dot p q:=by linarith only [sqNorm_pos _ mid',sm,normP,normQ]
  change 0<a k*b
  by_contra! wrong
  have rest (j) : a j*b≤0:=by
    by_cases left:j=i
    · subst j;simp [a,p]
    by_cases right:j=t i
    · subst j;simp [a,q]
    have equivalence:=common_side P M i j k left right ki kn
    change (0<a j ↔ 0<a k) at equivalence
    have nk:=determinant_ne P ij.1.symm kn.symm ki
    by_cases positive : 0<a k
    · have bneg:=le_of_not_gt (fun hb=>wrong.not_gt (mul_pos positive hb))
      exact mul_nonpos_of_nonneg_of_nonpos (equivalence.mpr positive).le bneg
    · have nk' : a k<0:=lt_of_le_of_ne (le_of_not_gt positive) nk
      have bpos:=le_of_not_gt (fun hb=>wrong.not_gt (mul_pos_of_neg_of_neg nk' hb))
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt fun jpos=>positive (equivalence.mp jpos)) bpos
  have common (j):0<dot mid (P.point j):=by
    have id:=chord_side p q (P.point j) S normP normQ
    have z: (S-dot p q)*(S+dot p q-dot mid (P.point j))≤0:=id ▸ rest j
    have q:=nonpos_of_mul_nonpos_right z coefficient
    linarith only [q,pos]
  have zero:=exchange_halves P.point t common
  have all:=regular_wind P hs budget
  rw [zero,abs_zero] at all;norm_num at all

theorem regular_order {s : ℝ} (P : AtRadius R s) (M : CappedMinimum 29 n r d)
    (hs : 1<s) (budget : (B17Unit22.DeepCircle.Q*r)^2≤1) :
    (∀ i,0≤cross (P.point i) (P.point (finRotate _ i))) ∨
    (∀ i,cross (P.point i) (P.point (finRotate _ i))≤0) := by
  let t:=finRotate R.row.walk.length
  let g:=fun i=>cross (P.point i) (P.point (t i))
  have circ:=(connected_minus_edge R.size.1 R.size.2).2
  have fixed (i):decide (0<g i)=decide (0<g (t i)):=by
    have a:=(circ.1 i)
    have b:=(circ.1 (t i))
    have A:=orientation_product P M hs budget i (t (t i)) a.2 b.1
    have B:=orientation_product P M hs budget (t i) i a.1.symm a.2.symm
    change 0<orient (P.point i) (P.point (t i)) (P.point (t (t i)))*g i at A
    change 0<orient (P.point (t i)) (P.point (t (t i))) (P.point i)*g (t i) at B
    rw [←orient_cyclic (P.point i) (P.point (t i)) (P.point (t (t i)))] at B
    apply decide_eq_decide.mpr
    rcases mul_pos_iff.mp A with ha|ha <;> rcases mul_pos_iff.mp B with hb|hb
    · exact iff_of_true ha.2 hb.2
    · exact (not_lt_of_ge ha.1.le hb.1).elim
    · exact (not_lt_of_ge hb.1.le ha.1).elim
    · exact iff_of_false (not_lt_of_ge ha.2.le) (not_lt_of_ge hb.2.le)
  have relation:=circ.2 (fun i=>decide (0<g i)) fixed
  by_cases positive : ∃ i,0<g i
  · obtain ⟨i,hit⟩:=positive
    exact Or.inl fun j=>((decide_eq_decide.mp (relation i j)).mp hit).le
  · exact Or.inr fun j=>le_of_not_gt (fun p=>positive ⟨j,p⟩)
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
