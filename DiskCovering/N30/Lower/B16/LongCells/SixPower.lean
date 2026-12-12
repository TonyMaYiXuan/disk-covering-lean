module

public import DiskCovering.N30.Lower.B16.LongCells.Minimum

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells.SixPower
open DiskCovering.Geometry.Basic (cross dot sqNorm vadd vsub)
open DiskCovering.N30.Lower.Classification Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights
open B15.PositiveCells
open scoped Classical
noncomputable section

def term (θ : ℝ) (u v : Point) := Real.sin θ*dot u v-Real.cos θ*cross u v

private theorem gram (u v : Point) : (dot u v)^2+(cross u v)^2=sqNorm u*sqNorm v:=by
  dsimp [dot,cross,sqNorm];ring

/-- Each ordered pair of unit rods contributes at least one to radial power
after division by the positive sine of the original half-window. -/
theorem pair_price {θ : ℝ} {n u v : Point} (sn : 0≤Real.sin θ) (cs : 0≤Real.cos θ)
    (unit : sqNorm n=1) (eu : sqNorm u=1) (ev : sqNorm v=1)
    (hu : Real.sin θ≤dot n u) (hv : Real.sin θ≤dot n v) (ord : cross u v≤0) :
    Real.sin θ≤term θ u v := by
  let d:=dot u v
  let x:=cross u v
  have sum : sqNorm (vadd u v)=2+2*d:=by
    have id : sqNorm (vadd u v)=sqNorm u+sqNorm v+2*d:=by dsimp [sqNorm,vadd,d,dot];ring
    rw [id,eu,ev];ring
  have proj : dot n (vadd u v)=dot n u+dot n v:=by dsimp [dot,vadd];ring
  have bigger:=pow_le_pow_left₀ (show 0≤2*Real.sin θ by positivity)
    (show 2*Real.sin θ≤dot n (vadd u v) by rw [proj];linarith only [hu,hv]) 2
  have total:=gram n (vadd u v)
  rw [unit,one_mul,sum] at total
  have allow : 0≤1+d-2*(Real.sin θ)^2:=by
    nlinarith only [total,bigger,sq_nonneg (cross n (vadd u v))]
  have id : d^2+x^2=1:=by simpa only [d,x,eu,ev,one_mul] using gram u v
  have one : d≤1:=le_of_sq_le_sq (by nlinarith only [id,sq_nonneg x]) (by norm_num)
  have squares : (Real.sin θ*(1-d))^2≤(Real.cos θ*(-x))^2:=by
    rw [mul_pow,mul_pow,neg_sq,show (Real.cos θ)^2=1-(Real.sin θ)^2 by
      linarith only [Real.sin_sq_add_cos_sq θ],show x^2=1-d^2 by linarith only [id]]
    nlinarith only [mul_nonneg (sub_nonneg.mpr one) allow]
  have cmp:=le_of_sq_le_sq squares (mul_nonneg cs (neg_nonneg.mpr ord))
  change Real.sin θ≤Real.sin θ*d-Real.cos θ*x
  linarith only [cmp]

/-- Exact chord identity for an arbitrary intermediate point on the same
physical polygonal chain and the two original circle anchors. -/
theorem identity {Q θ : ℝ} (hq : 0<Q) {p q : Point} (punit : sqNorm p=Q^2)
    (hd : dot p q=Q^2*Real.cos (2*θ)) (hc : cross p q=Q^2*Real.sin (2*θ)) (x : Point) :
    Real.sin θ*(Q^2-sqNorm x)=term θ (vsub x p) (vsub q x) := by
  let F:=endFrame Q 1 p
  have isDot (u v : Point) : dot (F u) (F v)=dot u v:=by
    have id : dot p u*dot p v+cross p u*cross p v=sqNorm p*dot u v:=by
      dsimp [dot,cross,sqNorm];ring
    rw [punit] at id
    change (dot p u/Q)*(dot p v/Q)+(1*cross p u/Q)*(1*cross p v/Q)=_
    field_simp [hq.ne']; nlinarith only [id]
  have norm : sqNorm (F x)=sqNorm x:=by
    simpa only [sqNorm,dot,pow_two] using isDot x x
  have fp : F p=(Q,0):=by
    apply Prod.ext
    · change dot p p/Q=Q
      apply (div_eq_iff hq.ne').mpr
      simpa only [sqNorm,dot,pow_two] using punit
    · simp [F,endFrame,cross];exact Or.inl (by ring)
  have fq : F q=(Q*Real.cos (2*θ),Q*Real.sin (2*θ)):=by
    apply Prod.ext
    · change dot p q/Q=_
      rw [hd];field_simp [hq.ne']
    · change 1*cross p q/Q=_
      rw [hc];field_simp [hq.ne']
  unfold term
  rw [←norm,←isDot (vsub x p) (vsub q x),←frame_turn hq punit (vsub x p) (vsub q x)]
  change Real.sin θ*(Q^2-sqNorm (F x))=Real.sin θ*dot (F (vsub x p)) (F (vsub q x))-
    Real.cos θ*cross (F (vsub x p)) (F (vsub q x))
  rw [show F (vsub x p)=vsub (F x) (F p) from frame_sub _ _ _ _,
    show F (vsub q x)=vsub (F q) (F x) from frame_sub _ _ _ _,fp,fq,
    Real.cos_two_mul,Real.sin_two_mul]
  dsimp only [sqNorm,vsub,dot,cross,Prod.fst,Prod.snd]
  linear_combination (-2*Q*(F x).2*Real.cos θ)*(Real.sin_sq_add_cos_sq θ)

private theorem left_split (θ : ℝ) (a b c u : Point) :
    term θ (vsub c a) u=term θ (vsub b a) u+term θ (vsub c b) u:=by
  dsimp [term,dot,cross,vsub];ring

private theorem right_split (θ : ℝ) (u a b c : Point) :
    term θ u (vsub c a)=term θ u (vsub b a)+term θ u (vsub c b):=by
  dsimp [term,dot,cross,vsub];ring

/-- Bilinear summation on the two original parts of the rod chain. Every
ordered pair, one rod before the selected vertex and one after, pays once. -/
theorem chord_price {m : ℕ} (θ : ℝ) (z : Fin (m+1)→Point) (v : Fin (m+1))
    (each : ∀ e f : Fin m,e≤f → Real.sin θ≤term θ (rodDelta z e) (rodDelta z f)) :
    (v.val:ℝ)*((m-v.val:ℕ):ℝ)*Real.sin θ≤
      term θ (vsub (z v) (z 0)) (vsub (z (Fin.last m)) (z v)) := by
  let j:=v.val
  have bound : j≤m:=Nat.le_of_lt_succ v.isLt
  let P (t : ℕ):=z ⟨min t m,by omega⟩
  have step (i : Fin m) : vsub (P (i.val+1)) (P i.val)=rodDelta z i:=by
    have top : P (i.val+1)=z i.succ:=congrArg z (Fin.ext (min_eq_left (by omega : i.val+1≤m)))
    have low : P i.val=z i.castSucc:=congrArg z (Fin.ext (min_eq_left (Nat.le_of_lt i.isLt)))
    change vsub (P (i.val+1)) (P i.val)=vsub (z i.succ) (z i.castSucc)
    rw [top,low]
  have left (k : ℕ) (jk : j≤k) (km : k<m) (d : ℕ) (dj : d≤j) :
      (d:ℝ)*Real.sin θ≤term θ (vsub (P d) (P 0)) (vsub (P (k+1)) (P k)) := by
    induction d with
    | zero => simp [term,cross,dot,vsub]
    | succ d ih =>
      have dm : d<m:=by omega
      let a:Fin m:=⟨d,dm⟩
      let b:Fin m:=⟨k,km⟩
      have paid:=each a b (show a≤b by change d≤k;omega)
      rw [←step a,←step b] at paid
      have prior:=ih (by omega)
      rw [left_split θ (P 0) (P d) (P (d+1))]
      push_cast
      change Real.sin θ≤term θ (vsub (P (d+1)) (P d)) (vsub (P (k+1)) (P k)) at paid
      linarith only [prior,paid]
  have right (d : ℕ) (room : j+d≤m) : (j:ℝ)*(d:ℝ)*Real.sin θ≤
      term θ (vsub (P j) (P 0)) (vsub (P (j+d)) (P j)) := by
    induction d with
    | zero => simp [term,cross,dot,vsub]
    | succ d ih =>
      have prior:=ih (by omega)
      have paid:=left (j+d) (by omega) (by omega) j le_rfl
      rw [show j+(d+1)=(j+d)+1 by omega,
        right_split θ (vsub (P j) (P 0)) (P j) (P (j+d)) (P ((j+d)+1))]
      push_cast
      linarith only [prior,paid]
  have all:=right (m-j) (by omega)
  rw [show j+(m-j)=m by omega] at all
  have at0 : P 0=z 0:=congrArg z (Fin.ext (min_eq_left (Nat.zero_le m)))
  have atj : P j=z v:=congrArg z (Fin.ext (min_eq_left bound))
  have atm : P m=z (Fin.last m):=congrArg z (Fin.ext (min_self m))
  rwa [at0,atj,atm] at all

theorem chain {m : ℕ} {Q θ : ℝ} (hq : 0<Q) (ht : 0<θ) (short : θ<Real.pi/2)
    (z : Fin (m+1)→Point) (v : Fin (m+1))
    (punit : sqNorm (z 0)=Q^2) (hd : dot (z 0) (z (Fin.last m))=Q^2*Real.cos (2*θ))
    (hc : cross (z 0) (z (Fin.last m))=Q^2*Real.sin (2*θ)) (order : SweepOrder z)
    (n : Point) (hn : sqNorm n=1) (paid : ∀e,sqNorm (rodDelta z e)=1 ∧ Real.sin θ≤dot n (rodDelta z e)) :
    sqNorm (z v)+(v.val:ℝ)*((m-v.val:ℕ):ℝ)≤Q^2 := by
  have sin:=Real.sin_pos_of_pos_of_lt_pi ht (by linarith only [short,Real.pi_pos])
  have cos:=Real.cos_nonneg_of_mem_Icc (x:=θ) ⟨by linarith only [ht,Real.pi_pos],short.le⟩
  have bound:=chord_price θ z v (fun e f ef=>pair_price sin.le cos hn (paid e).1 (paid f).1
    (paid e).2 (paid f).2 (order.clockwise e f ef))
  rw [←identity hq punit hd hc] at bound
  have scaled : (v.val:ℝ)*((m-v.val:ℕ):ℝ)≤Q^2-sqNorm (z v):=le_of_mul_le_mul_right (by
    simpa only [mul_comm (Real.sin θ)] using bound) sin
  linarith only [scaled]

theorem all_sites {ρ : ℝ} (M : StrictModel ρ) (hb : M.diagram.B=16)
    {w : Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (C : MinimumCell M w) (j : Fin (2*C.pairs+1)) :
    sqNorm (C.points j)+(j.val:ℝ)*((2*C.pairs-j.val:ℕ):ℝ)≤(scaled M).Q^2 := by
  let i:=C.first
  let k:=C.inside
  let θ:=sweep M i (k+2)
  let q:=(scaled M).Q
  have card : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  have two : 2≤(original M).val.B:=by omega
  have pos : 0<θ:=DiskCovering.N30.Lower.B16.LongCells.LimitPins.sweep_pos M i (k+2) C.room (by omega)
  have short:=(S.gap i (k+2) C.room C.gap).1
  have l:=(Finset.mem_filter.mp C.isolatedL).2
  have r:=(Finset.mem_filter.mp C.isolatedR).2
  have turn:=turn_of_isolated_ends M S.pins.balanced i (k+2) C.room two l r short C.loadL C.loadR C.gap
  obtain ⟨_,_,_,_,_,_,_,n,hn,pay⟩:=window_projection_axis M S.pins.balanced i k C.pairs C.room two
    C.loadL C.loadR l r pos short.le C.points C.ends C.legs ⟨turn,C.cone⟩
  have hq : 0<q:=zero_lt_one.trans (admissible M).1
  have norm : sqNorm (C.points 0)=q^2:=by rw [C.ends.1];exact (admissible M).2.1 i
  have sum:=sweep_frame_any M i (k+2)
  change dot ((scaled M).q i) ((scaled M).q (afterPin M i (k+2)))=q^2*Real.cos (2*θ) ∧
    cross ((scaled M).q i) ((scaled M).q (afterPin M i (k+2)))=q^2*Real.sin (2*θ) at sum
  change dot ((scaled M).q C.first) ((scaled M).q (afterPin M C.first (C.inside+2)))=_ ∧
    cross ((scaled M).q C.first) ((scaled M).q (afterPin M C.first (C.inside+2)))=_ at sum
  rw [←C.ends.1,←C.ends.2] at sum
  exact chain hq pos short C.points j norm sum.1 sum.2 C.order n hn pay

theorem physical {ρ : ℝ} (M : StrictModel ρ) (hb : M.diagram.B=16)
    {w : Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (C : MinimumCell M w) (six : C.band=.six) (j : Fin (2*C.pairs+1)) (mid : j.val=3) :
    sqNorm (C.points j)+9≤(scaled M).Q^2 := by
  have steps:=C.steps_eq
  rw [six] at steps
  change 6=2*C.pairs at steps
  have cost:=all_sites M hb S C j
  have right : 2*C.pairs-j.val=3:=by omega
  rw [right,mid] at cost
  norm_num at cost
  exact cost

/-- The middle site of the original six-rod gap stays strictly below the
inner boundary of every disk that reaches the target circle. -/
theorem inner {ρ : ℝ} (M : StrictModel ρ) (hb : M.diagram.B=16)
    {w : Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w)
    (six : C.band=.six) (j : Fin (2*C.pairs+1)) (mid : j.val=3) :
    sqNorm (C.points j)<((scaled M).Q-1)^2 := by
  have price:=physical M hb S C six j mid
  have five : (scaled M).Q<5:=by
    change (optimalRadius M.count)⁻¹<5
    apply (inv_lt_comm₀ (lt_trans (by norm_num : (0:ℝ)<1/5) M.above_fifth) (by norm_num)).mpr
    simpa only [one_div] using M.above_fifth
  nlinarith only [price,five]

theorem eight_interior {ρ : ℝ} (M : StrictModel ρ) (hb : M.diagram.B=16)
    {w : Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w)
    (eight : C.band=.eight) (j : Fin (2*C.pairs+1)) (lo : 2≤j.val) (hi : j.val≤6) :
    sqNorm (C.points j)<((scaled M).Q-1)^2 := by
  have steps:=C.steps_eq
  rw [eight] at steps
  change 8=2*C.pairs at steps
  have price : (12:ℝ)≤(j.val:ℝ)*((2*C.pairs-j.val:ℕ):ℝ):=by
    have v : 12≤j.val*(8-j.val):=by
      rcases (show j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 by omega) with eq|eq|eq|eq|eq <;>
        rw [eq] <;> decide
    have eq : 2*C.pairs-j.val=8-j.val:=by omega
    have v' : 12≤j.val*(2*C.pairs-j.val):=by rw [eq];exact v
    exact_mod_cast v'
  have pay:=all_sites M hb S C j
  have five : (scaled M).Q<5:=by
    change (optimalRadius M.count)⁻¹<5
    apply (inv_lt_comm₀ (lt_trans (by norm_num : (0:ℝ)<1/5) M.above_fifth) (by norm_num)).mpr
    simpa only [one_div] using M.above_fifth
  nlinarith only [price,pay,five]

end
end DiskCovering.N30.Lower.B16.LongCells.SixPower
