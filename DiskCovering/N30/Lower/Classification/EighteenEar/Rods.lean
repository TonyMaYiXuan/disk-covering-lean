module

public import DiskCovering.N30.Lower.Classification.EighteenEar.Domain
public import DiskCovering.N30.Lower.Classification.EighteenEar.Separation

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenEar
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

open TwoFan.Prices.Radial DiskCovering.N30.Lower.Classification.TwoFanRoleData DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount (length_vsub_zero length_le_radius_of_sqDist_le)
open scoped Classical BigOperators
noncomputable section

/-- All nine carriers, hosts, and shell sites are the old ones, including the
two skipped carriers inside the ear. Length units here are the unit disk's. -/
structure Rods (r : Fin 10) where
  a : Fin 9→ℝ
  g : Fin 9→ℝ
  w : Fin 9 → Point
  s : Fin 9 → Point
  o : Fin 9 → Point
  aperture : ∀ i,0≤a i ∧ a i≤0.219806
  same : ∀ i j,group r i=group r j → a i=a j
  funds : ∀ {m : ℕ} (e : Fin m→Fin 9),Function.Injective (fun i=>group r (e i)) →
    Real.pi-(18-(m:ℝ))*0.219806≤∑ i,a (e i)
  positive_turn : 2*Real.pi≤g 1+g 2+g 3+g 4+g 5+g 6+DiskCovering.Geometry.Basic.VectorAngle.angle (w 7) (w 1)
  signed_step : ∀ i,g i≤DiskCovering.Geometry.Basic.VectorAngle.angle (w i) (w (next i))
  owner_rad : ∀ i,radial (a i)≤(Q:ℝ)*length (o i)
  owner_leg : ∀ i,sqDist (w i) (o i)≤upperRadius^2
  forward_leg : ∀ i,sqDist (w i) (s (next i))≤upperRadius^2
  back_leg : ∀ i,sqDist (w i) (s i)≤upperRadius^2
  «seal» : length (vsub (s 8) (s 1))≤2*upperRadius
  repeated_site : r≠0 → o (repeated r)=o (next (repeated r))
  ear_owner : r≠9

variable {r : Fin 10} (H : Rods r)

private theorem step {x y : Point} (rod : sqDist x y≤upperRadius^2) :
    length (vsub x y)≤upperRadius:=length_le_radius_of_sqDist_le (by norm_num [upperRadius,upperRadiusQ]) rod

private theorem concatenated {a b c : Point} {u v : ℝ} (h : length (vsub a b)≤u) (j : length (vsub c b)≤v) :
    length (vsub a c)≤u+v := by
  have t:=length_vsub_triangle a b c
  rw [length_vsub_swap b c] at t
  linarith only [t,h,j]

private theorem drop_one {x y : Point} {t : ℝ} (h : t≤(Q:ℝ)*length y) (rod : sqDist x y≤upperRadius^2) :
    t-1≤(Q:ℝ)*length x := by
  have z:=length_vsub_triangle y x (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap y x] at z
  have q : 0≤(Q:ℝ):=by norm_num [Q]
  have u:=mul_le_mul_of_nonneg_left (show length y≤upperRadius+length x by linarith only [z,step rod]) q
  linarith only [scale_identity,u,h]

private theorem W (i : Fin 9) : radial (H.a i)-1≤(Q:ℝ)*length (H.w i) :=
  drop_one (H.owner_rad i) (H.owner_leg i)

private theorem short_length (i : Fin 9) : length (vsub (H.w i) (H.w (next i)))≤2*upperRadius:=by
  have h:=concatenated (step (H.forward_leg i)) (step (H.back_leg (next i)))
  linarith only [h]

private theorem closing_length : length (vsub (H.w 7) (H.w 1))≤4*upperRadius := by
  have a:=step (H.forward_leg 7)
  change length (vsub (H.w 7) (H.s 8))≤_ at a
  have b:=step (H.back_leg 1)
  have x:=length_vsub_triangle (H.w 7) (H.s 8) (H.w 1)
  have y:=length_vsub_triangle (H.s 8) (H.s 1) (H.w 1)
  rw [length_vsub_swap (H.s 1) (H.w 1)] at y
  linarith only [H.seal,a,b,x,y]

private theorem floor (i : Fin 9) : 3.58632≤radial (H.a i) :=
  radial_floor (H.aperture i).1 (H.aperture i).2

private theorem cap {v w : Point} {i j : Fin 9} {u t k : ℝ} (kp : 0<k)
    (ku : k+u≤3.58632) (kt : k+t≤3.58632)
    (a : radial (H.a i)-u≤(Q:ℝ)*length v) (b : radial (H.a j)-t≤(Q:ℝ)*length w)
    (rod : length (vsub v w)≤2*k*upperRadius) :
    DiskCovering.Geometry.Basic.VectorAngle.angle v w≤halfChord u k (H.a i)+halfChord t k (H.a j) :=
  chord kp a b (by linarith only [floor H i,ku]) (by linarith only [floor H j,kt]) rod

private theorem tip :
    DiskCovering.Geometry.Basic.VectorAngle.angle (H.w 7) (H.w 1)≤halfChord 1 1 (H.a 7)+halfChord 1 1 (H.a 1)+
      halfChord 2 1 (H.a 8)+halfChord 2 1 (H.a 0) := by
  have e := one_leg (by linarith only [floor H 7] : 1<radial (H.a 7)-1)
    (W H 7) (by rw [sqDist_swap]; exact H.forward_leg 7)
  have t := one_leg (by linarith only [floor H 1] : 1<radial (H.a 1)-1)
    (W H 1) (by rw [sqDist_swap]; exact H.back_leg 1)
  have ls : sqDist (H.s 8) (H.w 8)≤upperRadius^2:=by rw [sqDist_swap]; exact H.back_leg 8
  have js : sqDist (H.s 1) (H.w 0)≤upperRadius^2:=by rw [sqDist_swap]; exact H.forward_leg 0
  have l:=drop_one (W H 8) ls
  have j:=drop_one (W H 0) js
  have mid:=cap H (v:=H.s 8) (w:=H.s 1) (i:=8) (j:=0) (u:=2) (t:=2) (k:=1)
    (by norm_num) (by norm_num) (by norm_num) (by linarith only [l]) (by linarith only [j])
    (by simpa using H.seal)
  have a:=triangle (H.w 7) (H.s 8) (H.w 1)
  have b:=triangle (H.s 8) (H.s 1) (H.w 1)
  rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm (H.s 1) (H.w 1)] at b
  change DiskCovering.Geometry.Basic.VectorAngle.angle (H.w 7) (H.s 8) ≤ _ at e
  linarith only [a,b,e,t,mid]

private theorem boundary {i j v : Fin 9}
    (near : length (vsub (H.w v) (H.o i))≤3*upperRadius)
    (edge : length (vsub (H.w j) (H.w v))≤2*upperRadius)
    (closing : (Q:ℝ)*length (H.w i)<radial (H.a i)-0.98) :
    DiskCovering.Geometry.Basic.VectorAngle.angle (H.w j) (H.w i)≤
      halfChord 1 1 (H.a j)+halfChord 1 1 (H.a v)+halfChord 1 1.5 (H.a v)+halfChord 0 1.5 (H.a i)+0.066 := by
  have last:=small_phase (H.aperture i) (H.owner_rad i) closing (H.owner_leg i)
  have l:=cap H (v:=H.w j) (w:=H.w v) (i:=j) (j:=v) (u:=1) (t:=1) (k:=1)
    (by norm_num) (by norm_num) (by norm_num) (W H _) (W H _) (by simpa using edge)
  have m:=cap H (v:=H.w v) (w:=H.o i) (i:=v) (j:=i) (u:=1) (t:=0) (k:=1.5)
    (by norm_num) (by norm_num) (by norm_num) (W H _) (by simpa using H.owner_rad i)
    (by convert near using 1; ring)
  have a:=triangle (H.w j) (H.w v) (H.w i)
  have b:=triangle (H.w v) (H.o i) (H.w i)
  rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm (H.o i) (H.w i)] at b
  linarith only [a,b,l,m,last]

@[no_expose] def Rods.domain : Domain r := by
  let endAngle:=DiskCovering.Geometry.Basic.VectorAngle.angle (H.w 7) (H.w 1)
  refine ⟨H.a,H.g,endAngle,H.aperture,H.same,H.funds,H.positive_turn,?_,?_,?_,tip H,?_,?_,H.ear_owner⟩
  · intro i
    exact (H.signed_step i).trans (cap H (k:=1) (by norm_num) (by norm_num) (by norm_num)
      (W H i) (W H (next i)) (by simpa using short_length H i))
  · intro ne
    let j:=repeated r
    have same : H.o j=H.o (next j):=H.repeated_site ne
    have oR : radial (H.a j)-0≤(Q:ℝ)*length (H.o j):=by simpa using H.owner_rad j
    have ll:=one_leg (by linarith only [floor H j] : 1<radial (H.a j)-0) oR (H.owner_leg j)
    have rr:=one_leg (w := H.w (next j)) (by linarith only [floor H j] : 1<radial (H.a j)-0) oR
      (by rw [same]; exact H.owner_leg (next j))
    have tt:=triangle (H.w j) (H.o j) (H.w (next j))
    rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm (H.w j) (H.o j)] at tt
    linarith only [H.signed_step j,ll,rr,tt]
  · exact cap H (k:=2) (by norm_num) (by norm_num) (by norm_num) (W H 7) (W H 1)
      (by convert closing_length H using 1; ring)
  · intro left
    by_cases big : radial (H.a 1)-0.98≤(Q:ℝ)*length (H.w 1)
    · exact Or.inl ⟨(H.signed_step 1).trans (cap H (k:=1) (by norm_num) (by norm_num) (by norm_num)
        big (W H 2) (by simpa using short_length H 1)),
        cap H (k:=2) (by norm_num) (by norm_num) (by norm_num) (W H 7) big
          (by convert closing_length H using 1; ring)⟩
    · have eq : H.o 0=H.o 1:=by subst r; exact H.repeated_site (by decide)
      have a:=short_length H 8
      have b:=step (H.owner_leg 0)
      rw [eq] at b
      have near : length (vsub (H.w 8) (H.o 1))≤3*upperRadius:=by
        have t:=length_vsub_triangle (H.w 8) (H.w 0) (H.o 1)
        change length (vsub (H.w 8) (H.w 0))≤_ at a
        linarith only [t,a,b]
      exact Or.inr (boundary H near (short_length H 7) (lt_of_not_ge big))
  · intro right
    have closeReverse : length (vsub (H.w 1) (H.w 7))≤4*upperRadius:=by
      rw [length_vsub_swap]; exact closing_length H
    by_cases big : radial (H.a 7)-0.98≤(Q:ℝ)*length (H.w 7)
    · have step6 : next (6 : Fin 9) = 7 := by decide +kernel
      have edge := short_length H 6
      rw [step6] at edge
      have h:=cap H (k:=1) (by norm_num) (by norm_num) (by norm_num) (W H 6) big
          (by simpa using edge)
      change DiskCovering.Geometry.Basic.VectorAngle.angle (H.w 6) (H.w 7)≤_ at h
      have j:=cap H (k:=2) (by norm_num) (by norm_num) (by norm_num) (W H 1) big
          (by convert closeReverse using 1; ring)
      rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm (H.w 1) (H.w 7)] at j
      have signed := H.signed_step 6
      rw [step6] at signed
      exact Or.inl ⟨by linarith only [signed,h],j⟩
    · have eq : H.o 7=H.o 8:=by subst r; exact H.repeated_site (by decide)
      have a:=short_length H 8
      have b:=step (H.owner_leg 8)
      rw [←eq] at b
      have near : length (vsub (H.w 0) (H.o 7))≤3*upperRadius:=by
        have t:=length_vsub_triangle (H.w 0) (H.w 8) (H.o 7)
        rw [length_vsub_swap (H.w 0) (H.w 8)] at t
        change length (vsub (H.w 8) (H.w 0))≤_ at a
        linarith only [t,a,b]
      have adj : length (vsub (H.w 1) (H.w 0))≤2*upperRadius:=by rw [length_vsub_swap]; exact short_length H 0
      have last:=boundary H near adj (lt_of_not_ge big)
      rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm (H.w 1) (H.w 7)] at last
      exact Or.inr last

end
end DiskCovering.N30.Lower.Classification.EighteenEar
