module

public import DiskCovering.N30.Lower.B15.PositiveCells.ConeProjection

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross dot sqNorm vadd vsmul vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance DiskCovering.N30.Lower.B15.Endpoint
open scoped BigOperators Classical
noncomputable section

theorem second_axis {p q c : Point} {Q θ v : ℝ} (hq : 0<Q) (hunit : sqNorm q=Q^2)
    (hd : dot p q=Q^2*Real.cos (2*θ)) (hc : cross p q=Q^2*Real.sin (2*θ))
    (he : endFrame Q (-1) q c=(Q-Real.cos v,Real.sin v)) :
    endFrame Q 1 p (vsub q c)=(Real.cos (2*θ+v),Real.sin (2*θ+v)) := by
  let x:=vsub q c
  have eqx : dot q c/Q=Q-Real.cos v := congrArg Prod.fst he
  have eqy : (-1)*cross q c/Q=Real.sin v := congrArg Prod.snd he
  have u:= (div_eq_iff hq.ne').mp eqx
  have z:= (div_eq_iff hq.ne').mp eqy
  have dotx : dot q x=Q*Real.cos v := by
    dsimp [x,dot,vsub,sqNorm] at hunit u ⊢
    linarith only [u,hunit]
  have crx : cross q x=Q*Real.sin v := by
    dsimp [x,cross,vsub] at z ⊢
    linarith only [z]
  have d : sqNorm q*dot p x=dot p q*dot q x-cross p q*cross q x := by dsimp [sqNorm,dot,cross]; ring
  have e : sqNorm q*cross p x=cross p q*dot q x+dot p q*cross q x := by dsimp [sqNorm,dot,cross]; ring
  rw [hunit,hd,hc,dotx,crx] at d e
  apply Prod.ext
  · change dot p x/Q=_
    apply (div_eq_iff hq.ne').mpr
    apply mul_left_cancel₀ (sq_pos_of_pos hq).ne'
    rw [Real.cos_add]
    nlinarith only [d]
  · change 1*cross p x/Q=_
    rw [one_mul]
    apply (div_eq_iff hq.ne').mpr
    apply mul_left_cancel₀ (sq_pos_of_pos hq).ne'
    rw [Real.sin_add]
    nlinarith only [e]

theorem frame_sub (Q : ℝ) (p x y : Point) :
    endFrame Q 1 p (vsub x y)=vsub (endFrame Q 1 p x) (endFrame Q 1 p y) := by
  apply Prod.ext <;> dsimp [endFrame,dot,cross,vsub] <;> ring

theorem frame_turn {Q : ℝ} {p : Point} (hQ : 0<Q) (hp : sqNorm p=Q^2) (U V : Point) :
    cross (endFrame Q 1 p U) (endFrame Q 1 p V)=cross U V := by
  have a : dot p U*cross p V-cross p U*dot p V=sqNorm p*cross U V := by dsimp [dot,cross,sqNorm]; ring
  rw [hp] at a
  dsimp [endFrame,cross,dot] at ⊢
  dsimp [dot,cross] at a
  field_simp [hQ.ne']; nlinarith only [a]

private theorem frame_cone {U V E : Point} (Q : ℝ) (p : Point) (h : InRodCone U V E) :
    InRodCone (endFrame Q 1 p U) (endFrame Q 1 p V) (endFrame Q 1 p E) := by
  obtain ⟨a,b,ha,hb,rfl⟩:=h
  refine ⟨a,b,ha,hb,?_⟩
  apply Prod.ext <;> dsimp [endFrame,vadd,vsmul,dot,cross] <;> ring

theorem telescope {d : ℕ} (f : Fin (d+1) → ℝ) :
    (∑ e : Fin d,(f e.succ-f e.castSucc))=f (Fin.last d)-f 0 := by
  have h:=(Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [Finset.sum_sub_distrib]
  linarith

/-- A closed predicate on an actual physical leg, including either traversal
direction. The same nonnegative stress and minimum realize the entire path. -/
def LoadedStep {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (s : State D) (w : Leg D → ℝ) (x y : Point) : Prop :=
  ∃ l,0<w l ∧ ((x=s.c (site l) ∧ y=tip s l) ∨ (y=s.c (site l) ∧ x=tip s l))

/-- A coordinate-free long-cell exclusion at the true limiting radius. The
path starts and ends at positive original switches of an actual interval of
owners. The geometric test is an oriented end-rod cone in world coordinates.
It involves no fitted angles, comparison diagram, root radius replacement,
owner payment assumption or a priori cap on the number of rods. -/
theorem window_projection_axis {ρ : ℝ} (M : StrictModel ρ)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)
    (i : Fin (original M).val.B) (k m : ℕ) (hk : k+2≤(original M).val.B)
    (two : 2≤(original M).val.B)
    (hi : 0<radialWeight (scaled M) w i)
    (hj : 0<radialWeight (scaled M) w (afterPin M i (k+2)))
    (aloneL : ∀ t,(scaled M).q t=(scaled M).q i → t=i)
    (aloneR : ∀ t,(scaled M).q t=(scaled M).q (afterPin M i (k+2)) → t=afterPin M i (k+2))
    (positive : 0<sweep M i (k+2))
    (hshort : sweep M i (k+2)≤Real.pi/2) (z : Fin (2*m+1) → Point)
    (ends : z 0=(scaled M).q i ∧ z (Fin.last (2*m))=(scaled M).q (afterPin M i (k+2)))
    (legs : ∀ e : Fin (2*m),LoadedStep (scaled M) w (z e.castSucc) (z e.succ))
    (angles : let s:=scaled M
      let j:=afterPin M i (k+2)
      let U:=vsub (s.c (site (.inr (i,true)))) (s.q i)
      let V:=vsub (s.q j) (s.c (site (.inr (j,false))))
      0≤cross V U ∧ ∀ e : Fin (2*m),InRodCone U V (vsub (z e.succ) (z e.castSucc))) :
    let θ:=sweep M i (k+2)
    let q:=(scaled M).Q
    let α:=Real.arcsin (optimalRadius M.count)
    ∃ v,0<v ∧ θ+v≤Real.pi/2 ∧ θ≤2*DiskCovering.N30.Lower.B15.Endpoint.beta q v+k*α ∧ q*Real.sin θ≤m ∧
      (m:ℝ)*Real.sin (θ+v)≤q*Real.sin θ ∧ Real.pi≤θ+((original M).val.B-(k+2):ℕ)*α
      ∧ ∃ n : Point,sqNorm n=1 ∧ ∀e : Fin (2*m),let d:=vsub (z e.succ) (z e.castSucc)
          sqNorm d=1 ∧ Real.sin θ≤dot n d := by
  let s:=scaled M
  let A:=sweptArcs M i (k+2)
  let j:=afterPin M i (k+2)
  let θ:=sweep M i (k+2)
  let p:=s.q i
  let q:=s.q j
  let r:=optimalRadius M.count
  let U:=vsub (s.c (site (.inr (i,true)))) p
  let V:=vsub q (s.c (site (.inr (j,false))))
  let F:=endFrame s.Q 1 p
  let E (e : Fin (2*m)):=F (vsub (z e.succ) (z e.castSucc))
  obtain ⟨hcard,hsum,hL,hR,hne⟩:=swept_data M i k hk
  obtain ⟨u,v,hu,hu',hv,hv',eu,ev,paid,circle⟩:=paid_ends_of_unique M H i j hi hj A hL hR hne two aloneL aloneR
  change A.card=k+2 at hcard
  change (∑ l∈A,assignedArc M l)=θ at hsum
  change (∑ l∈A,assignedArc M l)≤_+((A.card-2:ℕ):ℝ)*Real.arcsin r at paid
  change Real.pi≤(∑ l∈A,assignedArc M l)+(((original M).val.B-A.card:ℕ):ℝ)*Real.arcsin r at circle
  rw [hsum,hcard,show k+2-2=k by omega] at paid
  rw [hsum,hcard] at circle
  have hQ : 0<s.Q:=zero_lt_one.trans (admissible M).1
  have punit : sqNorm p=s.Q^2 := (admissible M).2.1 i
  have fp : F p=(s.Q,0) := by
    apply Prod.ext
    · change dot p p/s.Q=s.Q
      apply (div_eq_iff hQ.ne').mpr
      simpa [sqNorm,dot,pow_two] using punit
    · simp [F,endFrame,cross]; left; ring
  have hsweep := sweep_frame_any M i (k+2)
  change dot p q=s.Q^2*Real.cos (2*θ) ∧ cross p q=s.Q^2*Real.sin (2*θ) at hsweep
  have fq : F q=(s.Q*Real.cos (2*θ),s.Q*Real.sin (2*θ)) := by
    apply Prod.ext
    · change dot p q/s.Q=s.Q*Real.cos (2*θ)
      rw [hsweep.1]; field_simp [hQ.ne']
    · change 1*cross p q/s.Q=s.Q*Real.sin (2*θ)
      rw [hsweep.2]; field_simp [hQ.ne']
  have hU : F U=(-Real.cos u,Real.sin u) := by
    change endFrame _ _ _ (vsub _ p)=_
    rw [frame_sub,eu,show endFrame s.Q 1 p p=(s.Q,0) from fp]
    apply Prod.ext <;> dsimp [vsub] <;> ring
  have hV : F V=(Real.cos (2*θ+v),Real.sin (2*θ+v)) :=
    second_axis hQ ((admissible M).2.1 j) hsweep.1 hsweep.2 ev
  have he (e : Fin (2*m)) : sqNorm (E e)=1 := by
    obtain ⟨l,hpL,hs|hs⟩:=legs e
    · change sqNorm (endFrame _ 1 _ (vsub _ _))=1
      rw [frame_sub]
      change sqDist (F (z e.succ)) (F (z e.castSucc))=1
      rw [frame_distance hQ (by norm_num : (1:ℝ)^2=1) punit,hs.1,hs.2]
      exact unit_of_positive H _ hpL
    · change sqNorm (endFrame _ 1 _ (vsub _ _))=1
      rw [frame_sub]
      change sqDist (F (z e.succ)) (F (z e.castSucc))=1
      rw [frame_distance hQ (by norm_num : (1:ℝ)^2=1) punit,hs.1,hs.2]
      have hsym (x y : Point) : sqDist x y=sqDist y x := by dsimp [sqDist]; ring
      rw [hsym]
      exact unit_of_positive H _ hpL
  have delta (e : Fin (2*m)) : E e=vsub (F (z e.succ)) (F (z e.castSucc)) := frame_sub _ _ _ _
  have hx : ∑ e,(E e).1=s.Q*Real.cos (2*θ)-s.Q := by
    simp only [delta,vsub]
    rw [telescope (fun e => (F (z e)).1),ends.1,ends.2,fp,fq]
  have hy : ∑ e,(E e).2=s.Q*Real.sin (2*θ) := by
    simp only [delta,vsub]
    rw [telescope (fun e => (F (z e)).2),ends.1,ends.2,fp,fq,sub_zero]
  have turn : 0≤cross (F V) (F U) := by rw [frame_turn hQ punit]; exact angles.1
  have inside (e : Fin (2*m)) : InRodCone (F U) (F V) (E e) := frame_cone _ _ (angles.2 e)
  rw [hU,hV] at turn
  simp only [hU,hV] at inside
  obtain ⟨hwin,hch,hproj,n,un,charges⟩:=cone_projection_axis hQ positive hshort hu hu' hv hv' E he hx hy turn inside
  let axis : Point:=((p.1*n.1-p.2*n.2)/s.Q,(p.2*n.1+p.1*n.2)/s.Q)
  have norm (x : Point) : sqNorm (F x)=sqNorm x:=by
    have id : (dot p x)^2+(cross p x)^2=sqNorm p*sqNorm x:=by dsimp [sqNorm,dot,cross];ring
    rw [punit] at id
    dsimp only [F,endFrame,sqNorm,Prod.fst,Prod.snd]
    dsimp only [sqNorm] at id
    field_simp [hQ.ne']; nlinarith only [id]
  refine ⟨(u+v)/2,by linarith only [hu,hv],hwin,paid,hch,hproj,circle,axis,?_,fun e=>?_⟩
  · have id : (p.1*n.1-p.2*n.2)^2+(p.2*n.1+p.1*n.2)^2=sqNorm p*sqNorm n:=by
      dsimp [sqNorm];ring
    rw [punit,un,mul_one] at id
    dsimp only [sqNorm,axis,Prod.fst,Prod.snd]
    field_simp [hQ.ne']; nlinarith only [id]
  · have same (d : Point) : dot n (F d)=dot axis d:=by dsimp [F,axis,endFrame,dot,cross];ring
    exact ⟨(norm _).symm.trans (he e),(charges e).trans_eq (same _)⟩

theorem window_projection {ρ : ℝ} (M : StrictModel ρ)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)
    (i : Fin (original M).val.B) (k m : ℕ) (hk : k+2≤(original M).val.B)
    (two : 2≤(original M).val.B)
    (hi : 0<radialWeight (scaled M) w i)
    (hj : 0<radialWeight (scaled M) w (afterPin M i (k+2)))
    (aloneL : ∀ t,(scaled M).q t=(scaled M).q i → t=i)
    (aloneR : ∀ t,(scaled M).q t=(scaled M).q (afterPin M i (k+2)) → t=afterPin M i (k+2))
    (positive : 0<sweep M i (k+2))
    (hshort : sweep M i (k+2)≤Real.pi/2) (z : Fin (2*m+1) → Point)
    (ends : z 0=(scaled M).q i ∧ z (Fin.last (2*m))=(scaled M).q (afterPin M i (k+2)))
    (legs : ∀ e : Fin (2*m),LoadedStep (scaled M) w (z e.castSucc) (z e.succ))
    (angles : let s:=scaled M
      let j:=afterPin M i (k+2)
      let U:=vsub (s.c (site (.inr (i,true)))) (s.q i)
      let V:=vsub (s.q j) (s.c (site (.inr (j,false))))
      0≤cross V U ∧ ∀ e : Fin (2*m),InRodCone U V (vsub (z e.succ) (z e.castSucc))) :
    let θ:=sweep M i (k+2)
    let q:=(scaled M).Q
    let α:=Real.arcsin (optimalRadius M.count)
    ∃ v,0≤v ∧ θ+v≤Real.pi/2 ∧ θ≤2*DiskCovering.N30.Lower.B15.Endpoint.beta q v+k*α ∧ q*Real.sin θ≤m ∧
      (m:ℝ)*Real.sin (θ+v)≤q*Real.sin θ ∧ Real.pi≤θ+((original M).val.B-(k+2):ℕ)*α := by
  obtain ⟨v,h0,h1,h2,h3,h4,h5,_⟩:=window_projection_axis M H i k m hk two hi hj aloneL aloneR
    positive hshort z ends legs angles
  exact ⟨v,h0.le,h1,h2,h3,h4,h5⟩

theorem actual_window_absurd {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)
    (i : Fin (original M).val.B) (k m : ℕ) (hk : k+2≤15) (hm : 2≤m)
    (hi : 0<radialWeight (scaled M) w i)
    (hj : 0<radialWeight (scaled M) w (afterPin M i (k+2)))
    (hshort : sweep M i (k+2)≤Real.pi/2) (z : Fin (2*m+1) → Point)
    (ends : z 0=(scaled M).q i ∧ z (Fin.last (2*m))=(scaled M).q (afterPin M i (k+2)))
    (legs : ∀ e : Fin (2*m),LoadedStep (scaled M) w (z e.castSucc) (z e.succ))
    (angles : let s:=scaled M
      let j:=afterPin M i (k+2)
      let U:=vsub (s.c (site (.inr (i,true)))) (s.q i)
      let V:=vsub (s.q j) (s.c (site (.inr (j,false))))
      0≤cross V U ∧ ∀ e : Fin (2*m),InRodCone U V (vsub (z e.succ) (z e.castSucc))) : False := by
  let s:=scaled M
  let A:=sweptArcs M i (k+2)
  let j:=afterPin M i (k+2)
  let θ:=sweep M i (k+2)
  let p:=s.q i
  let q:=s.q j
  let r:=optimalRadius M.count
  let U:=vsub (s.c (site (.inr (i,true)))) p
  let V:=vsub q (s.c (site (.inr (j,false))))
  let F:=endFrame s.Q 1 p
  let E (e : Fin (2*m)):=F (vsub (z e.succ) (z e.castSucc))
  have hB' : (original M).val.B=15 := by rw [show (original M).val=M.diagram from M.trace_initial,hB]
  obtain ⟨hcard,hsum,hL,hR,hne⟩:=swept_data M i k (by simpa only [hB'] using hk)
  obtain ⟨u,v,hu,hu',hv,hv',eu,ev,paid,circle⟩:=paid_actual_ends M hB H i j hi hj A hL hR hne
  change A.card=k+2 at hcard
  change (∑ l∈A,assignedArc M l)=θ at hsum
  change (∑ l∈A,assignedArc M l)≤_+((A.card-2:ℕ):ℝ)*Real.arcsin r at paid
  change Real.pi≤(∑ l∈A,assignedArc M l)+((15-A.card:ℕ):ℝ)*Real.arcsin r at circle
  rw [hsum,hcard,show k+2-2=k by omega] at paid
  rw [hsum,hcard,show 15-(k+2)=13-k by omega,Nat.cast_sub (by omega : k≤13)] at circle
  have hMin : r≤(original M).val.rho := csInf_le (feasible_bddBelow _)
    ⟨_,Classification.LimitDiagram.sites_cover (original M)⟩
  have hR : 0<r := by dsimp [r]; linarith [M.above_fifth]
  have hUr : r<upperRadius := hMin.trans_lt ((original M).val.rho_lt.trans radius_lt_upperRadius)
  have hQ : 0<s.Q:=zero_lt_one.trans (admissible M).1
  have hQr : s.Q*r=1 := inv_mul_cancel₀ hR.ne'
  have hqlo : 9/2≤s.Q := by
    change 9/2≤r⁻¹
    apply (le_inv_comm₀ (by norm_num) hR).mpr
    norm_num [upperRadius,upperRadiusQ] at hUr ⊢
    linarith
  have hqhi : s.Q<5 := by
    change r⁻¹<5
    apply (inv_lt_comm₀ hR (by norm_num)).mpr
    simpa using M.above_fifth
  have hα:=alpha_bound hR hUr
  have hk' : (k:ℝ)≤13 := by exact_mod_cast (show k≤13 by omega)
  have hθ : 0<θ := by
    have hc:=mul_le_mul_of_nonneg_left hα (by linarith : 0≤13-(k:ℝ))
    norm_num only [Nat.cast_ofNat] at circle
    linarith only [circle,hc,(Nat.cast_nonneg k : (0:ℝ)≤k),Real.pi_gt_three]
  obtain ⟨v',v0,hwin,paid',hch,hproj,_,_⟩:=window_projection_axis M H i k m (by omega) (by omega) hi hj
    (fun _ eq=>positive_switch_injective M hB eq) (fun _ eq=>positive_switch_injective M hB eq) hθ hshort z ends legs angles
  exact no_long_window m k hm (by omega) hqlo hqhi hR hQr hUr v0 hwin paid'
    (by simpa only [Nat.cast_ofNat] using circle) hch hproj

end
end DiskCovering.N30.Lower.B15.PositiveCells
