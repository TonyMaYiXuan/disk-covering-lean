module

public import DiskCovering.N30.Lower.B18.K9.Path.CutRebate

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Path.NinePath.OneEndpoint
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.OriginalEars
noncomputable section

/-- Chord supports and a single common-owner rebate for a two-edge ear cut. -/
structure Tariff (n : ℕ) where
  slope : ℚ
  charge : ℚ
  alpha : ℚ
  cutoff : ℚ
  rows : Fin n → ℚ×ℚ

variable {n : ℕ} (p : Tariff n)
def tax (s : ℝ):=max 0 ((p.alpha:ℝ)*((p.cutoff:ℝ)^2-s))
def line (i : Fin n) : ChordBill:=⟨0,(p.rows i).1,1/2,(p.rows i).2⟩
def good (i : Fin n) (l u : ℚ): Prop:=
  let L:=q-1
  let s:=Classification.ThreeEdge.Price.sine l
  let k:=s*Classification.ThreeEdge.Price.cosine u+(line p i).quad*s^2
  let h:=(line p i).cap+p.slope*u-p.charge
  h≤k*L^2+p.alpha*(p.cutoff^2-L^2) ∧ h≤k*L*p.cutoff
instance (i : Fin n) (l u : ℚ) : Decidable (good p i l u):=by unfold good;infer_instance
def tree : ℕ→ℚ→ℚ→Bool
  | 0,l,u=>decide (∃i,good p i l u)
  | n+1,l,u=>if ∃i,good p i l u then true else tree n l ((l+u)/2) && tree n ((l+u)/2) u
theorem cut (positive : 0≤p.alpha) (slope0 : 0≤p.slope) (cutoff : q-1<p.cutoff)
    (lines_checked : ∀i,0≤(line p i).quad ∧ cutTree (line p i) 15 0 32768=true)
    (cut_checked : tree p 18 0 0.5654=true) {a b : Point} {t d u : ℝ} (G : EarGeometry a b t d) (low : (q:ℝ)-1≤u)
    (other : ((q:ℝ)-1)*u≤((q:ℝ)*length a)*((q:ℝ)*length b)) :
    (p.slope:ℝ)*t-(p.charge:ℝ)-tax p (u^2)≤cross a b/(2*upperRadius^2)-chordCapacity (1/2) d:=by
  let L:ℝ:=(q:ℝ)-1
  let goal:=(p.slope:ℝ)*t-(p.charge:ℝ)-tax p (u^2)≤cross a b/(2*upperRadius^2)-chordCapacity (1/2) d
  have leaf (l v : ℚ) (lo : 0≤l) (hi : v≤2) (left : (l:ℝ)≤t) (right : t≤(v:ℝ))
      (ok : ∃i,good p i l v) : goal:=by
    obtain ⟨i,aa,bb⟩:=ok
    let r:=line p i;let s:=Classification.ThreeEdge.Price.sine l;let c:=Classification.ThreeEdge.Price.cosine v;let k:=s*c+r.quad*s^2
    have r0:=(Rat.cast_nonneg (K:=ℝ)).mpr (lines_checked i).1
    have s0 : 0≤(s:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
    have c0 : 0≤(c:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
    have k0 : 0≤(k:ℝ):=by dsimp only [k];push_cast;positivity
    have rate:=chord_support r ⟨le_rfl,(lines_checked i).1⟩ (lines_checked i).2 G.d0 G.d1
    have hlin : (r.lin:ℝ)=0:=by simp [r,line]
    have hang : (r.angle:ℝ)=1/2:=by simp [r,line]
    rw [hlin,hang] at rate
    obtain ⟨sl,cl⟩:=Classification.ThreeEdge.Price.half_angles lo hi left right
    have geo:=DiskCovering.N30.Lower.B18.K9.Path.NinePath.Rebate.geometry G s0 c0 r0 sl cl
    have lhs : (r.cap:ℝ)+(p.slope:ℝ)*(v:ℝ)-(p.charge:ℝ)≤(k:ℝ)*L^2+(p.alpha:ℝ)*((p.cutoff:ℝ)^2-L^2):=by
      have h:=Rat.cast_le (K:=ℝ).mpr aa;dsimp only [r,k,s,c,L];push_cast at h ⊢;exact h
    have rhs : (r.cap:ℝ)+(p.slope:ℝ)*(v:ℝ)-(p.charge:ℝ)≤(k:ℝ)*L*(p.cutoff:ℝ):=by
      have h:=Rat.cast_le (K:=ℝ).mpr bb;dsimp only [r,k,s,c,L];push_cast at h ⊢;exact h
    have corner:=DiskCovering.N30.Lower.B18.K9.Path.NinePath.Rebate.one_ray (k:=(k:ℝ)*L) (u:=(p.cutoff:ℝ)) (z:=(p.alpha:ℝ)) (Rat.cast_nonneg.mpr positive) low
      (by have h:=Rat.cast_lt (K:=ℝ).mpr cutoff;push_cast at h;exact h) (mul_nonneg k0 (by norm_num [L,q,upperRadiusQ]))
      (by nlinarith only [lhs]) rhs
    have paid:=mul_le_mul_of_nonneg_right other k0
    change _≤_+tax p (u^2) at corner
    dsimp only [goal,k,L] at corner paid ⊢
    push_cast at corner paid
    nlinarith only [rate,geo,corner,paid,mul_le_mul_of_nonneg_left right (Rat.cast_nonneg.mpr slope0)]
  have descend (n : ℕ) (l v : ℚ) (lo : 0≤l) (hi : v≤2) (left : (l:ℝ)≤t) (right : t≤(v:ℝ))
      (h : tree p n l v=true) : goal:=by
    induction n generalizing l v with
    | zero=>exact leaf l v lo hi left right (of_decide_eq_true h)
    | succ n ih=>
      by_cases ok : ∃i,good p i l v
      · exact leaf l v lo hi left right ok
      simp only [tree,ite_eq_right ok,Bool.and_eq_true] at h
      have order:=Rat.cast_le.mp (left.trans right)
      rcases le_total t (((l+v)/2:ℚ):ℝ) with yes|no
      · exact ih l _ lo (by linarith only [order,hi]) left yes h.1
      · exact ih _ v (by linarith only [order,lo]) hi no right h.2
  exact descend 18 0 0.5654 (by norm_num) (by norm_num) (by simpa using G.t0) (by exact_mod_cast G.t1) cut_checked

end
end DiskCovering.N30.Lower.B18.K9.Path.NinePath.OneEndpoint
