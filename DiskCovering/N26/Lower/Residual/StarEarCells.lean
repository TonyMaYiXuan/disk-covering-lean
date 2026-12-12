module

public import DiskCovering.N26.Lower.Residual.StarEarArc

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.EarArc
open DiskCovering.N26.Lower.Exact (workingUpper_pos)

open DiskCovering.Exact.Interval DiskCovering.N26.Lower.Residual.Star.Radical DiskCovering.N26.Lower.Residual.Star.Envelope DiskCovering.N26.Lower.Residual.Star.Six Geometry.Circle.HarmonicCircleMass Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section

structure Price extends Row where
  mix : ℚ
  shoulder : ℚ

def Price.good (r : Price) : Prop := r.positive ∧ 0≤r.mix ∧ r.mix≤1
instance (r : Price) : Decidable r.good := by unfold Price.good; infer_instance

def Price.cap (r : Price) (marked near : Bool) : ℚ :=
  if near then (if marked then r.shoulder else r.near) else r.far

def Price.cost (r : Price) (marked : Bool) (a : Association) : ℝ :=
  let angle := Geometry.Basic.VectorAngle.angle a.w a.x
  let paid := r.phi a.T
  let star := (r.μ:ℝ)*r.star a
  let own := r.owner a.O
  if marked then (1-(r.mix:ℝ))*angle+paid+star+
    (if a.near then 3/2*own+(r.mix:ℝ)*Real.arcsin (1/a.T) else 1/2*own)
  else angle+paid+star+own

def Price.cell (r : Price) (t : Bounds) (v lo hi : ℚ) : Bool :=
  let o : Bounds := ⟨lo,hi⟩
  let e := endpointUp o t
  let p := r.ownerUp o
  let sh := r.phiUp t
  let f := (1-r.mix)*e+sh
  decide (t.hi<lo-2 ∨ (2<lo ∧ 1<t.lo ∧ f+p/2≤r.far ∧ (2+r.hi<t.lo ∨
    (e+sh+r.μ*v+p≤r.near ∧ f+r.μ*v+3/2*p+r.mix*radiusCap t.lo≤r.shoulder))))

def Price.checkT (r : Price) (t : Bounds) (v : ℚ) : Bool :=
  (decide (2+r.hi<t.lo) || DiskCovering.N26.Lower.Residual.Star.Six.starCheck r.β r.γ r.lo r.hi t v) &&
    smallTree (r.cell t v) 21 (326/100) (427/100)

theorem Price.checkT_sound (r : Price) (hp : r.good) {t : Bounds} {v : ℚ}
    (ok : r.checkT t v=true) (a : Association) (ht : Contains t a.T)
    (hx : a.X∈Set.Icc (r.lo:ℝ) (r.hi:ℝ)) (m : Bool) (middle : a.near=false → m=true) :
    r.cost m a≤(r.cap m a.near:ℝ) := by
  obtain ⟨st,ot⟩ := Bool.and_eq_true_iff.mp ok
  have cant (hn : a.near=true) (bad : 2+r.hi<t.lo) : False := by
    have lo : 2+(r.hi:ℝ)<(t.lo:ℝ) := by exact_mod_cast bad
    linarith only [(a.bridge hn).2,(abs_le.mp a.projected).2,hx.2,ht.1,lo]
  have sc (hn : a.near=true) : r.star a≤(v:ℝ) := by
    rcases Bool.or_eq_true_iff.mp st with erased|tree
    · exact False.elim (cant hn (of_decide_eq_true erased))
    · rw [Six.Row.star,ite_eq_left hn]
      exact DiskCovering.N26.Lower.Residual.Star.Six.starCheck_sound hp.1.2.2.2.1.le hp.1.1 tree a ht hx hn
  refine (smallTree_sound (P:=fun o => o=a.O → r.cost m a≤(r.cap m a.near:ℝ)) ?_ ot
    (by
      have bounds : (326/100:ℝ)≤a.O ∧ a.O≤(427/100:ℝ) := a.o_range
      simpa only [Contains,Rat.cast_div,Rat.cast_ofNat] using bounds)) rfl
  intro lo hi test o ho eq
  subst o
  simp only [Price.cell,decide_eq_true_eq] at test
  rcases test with empty|⟨ol,tl,far,near⟩
  · have h : (t.hi:ℝ)<(lo:ℝ)-2 := by exact_mod_cast empty
    linarith only [h,ht.2,ho.1,a.feasible]
  let O : Bounds := ⟨lo,hi⟩
  have op := r.owner_sound hp.1 (by linarith : 0<lo) ho
  have sh := r.phi_sound hp.1 (by linarith : 0<t.lo) ht
  have e := endpointUp_sound (o:=O) ol tl
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right ho.1 1) workingUpper_pos.le).trans a.actual_w)
    (a.actual_t ▸ ht) a.actual_rod
  have tp : (0:ℝ)<t.lo := by exact_mod_cast (show 0<t.lo by linarith)
  have alpha := (Real.arcsin_le_arcsin (one_div_le_one_div_of_le tp ht.1)).trans (radiusCap_sound tl)
  have mu : (0:ℝ)≤r.μ := by exact_mod_cast hp.1.2.2.2.2.2.1
  have th : (0:ℝ)≤r.mix := by exact_mod_cast hp.2.1
  have one : 0≤1-(r.mix:ℝ) := sub_nonneg.mpr (by exact_mod_cast hp.2.2)
  have mixE := mul_le_mul_of_nonneg_left e one
  have costF : (1-(r.mix:ℝ))*(endpointUp O t:ℝ)+(r.phiUp t:ℝ)+(r.ownerUp O:ℝ)/2≤(r.far:ℝ) := by exact_mod_cast far
  cases h : a.near with
  | false =>
    have z : r.star a=0 := by simp [Six.Row.star,h]
    rw [middle h]
    simp only [Price.cost,Price.cap,h,z,ite_true,Bool.false_eq_true,ite_false,mul_zero,add_zero]
    linarith only [mixE,sh,op,costF]
  | true =>
    rcases near with out|⟨normal,base⟩
    · exact False.elim (cant h out)
    have N : (endpointUp O t:ℝ)+(r.phiUp t:ℝ)+(r.μ:ℝ)*(v:ℝ)+(r.ownerUp O:ℝ)≤(r.near:ℝ) := by exact_mod_cast normal
    have B : (1-(r.mix:ℝ))*(endpointUp O t:ℝ)+(r.phiUp t:ℝ)+(r.μ:ℝ)*(v:ℝ)+
        (3:ℝ)/2*(r.ownerUp O:ℝ)+(r.mix:ℝ)*(radiusCap t.lo:ℝ)≤(r.shoulder:ℝ) := by
      have hcast := (Rat.cast_le (K:=ℝ)).mpr base
      push_cast at hcast
      exact hcast
    have stars := mul_le_mul_of_nonneg_left (sc h) mu
    have ang := mul_le_mul_of_nonneg_left alpha th
    cases m <;> simp only [Price.cost,Price.cap,h,ite_true,ite_false,Bool.false_eq_true] <;>
      linarith only [mixE,e,op,sh,stars,N,B,ang]

def Price.verifyTable (r : Price) : Table → ℚ → ℚ → Bool
  | .leaf v,l,h => r.checkT ⟨l,h⟩ (v/100000)
  | .split a b,l,h => r.verifyTable a l ((l+h)/2) && r.verifyTable b ((l+h)/2) h

theorem Price.verifyTable_sound (r : Price) (hp : r.good) (f : Table) {l h : ℚ}
    (ok : r.verifyTable f l h=true) (a : Association) (ht : Contains ⟨l,h⟩ a.T)
    (hx : a.X∈Set.Icc (r.lo:ℝ) (r.hi:ℝ)) (m : Bool) (middle : a.near=false → m=true) :
    r.cost m a≤(r.cap m a.near:ℝ) := by
  induction f generalizing l h with
  | leaf v => exact r.checkT_sound hp ok a ht hx m middle
  | split left right ihl ihr =>
    obtain ⟨lc,rc⟩ := Bool.and_eq_true_iff.mp ok
    by_cases cut : a.T≤(((l+h)/2:ℚ):ℝ)
    · exact ihl lc ⟨ht.1,cut⟩
    · exact ihr rc ⟨le_of_not_ge cut,ht.2⟩

def Price.verify (r : Price) (code : Exact.Certificate.CompactStream.Payload) : Bool :=
  decide r.good && decide (6*r.near+r.shoulder+r.far+9*r.unused<Six.Row.piLo*r.total) && r.unusedCheck &&
    match Exact.Certificate.CompactStream.parse code (readTable 22) with
    | some f => r.verifyTable f (126/100) (427/100)
    | none => false

theorem Price.bounds (r : Price) {code : Exact.Certificate.CompactStream.Payload} (ok : r.verify code=true) :
    r.good ∧ 6*r.near+r.shoulder+r.far+9*r.unused<Six.Row.piLo*r.total ∧
    (∀ o : ℝ,o∈Set.Icc (326/100:ℝ) (427/100) → r.owner o≤(r.unused:ℝ)) ∧
    ∀ a : Association,a.X∈Set.Icc (r.lo:ℝ) (r.hi:ℝ) → ∀ m : Bool,(a.near=false → m=true) →
      r.cost m a≤(r.cap m a.near:ℝ) := by
  simp only [Price.verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨good,gap⟩,unused⟩,tree⟩ := ok
  refine ⟨good,gap,?_,?_⟩
  · intro o ho
    apply smallTree_sound (P:=fun x => r.owner x≤(r.unused:ℝ)) (fun h x hx => ?_) unused
      (by
        have bounds : (326/100:ℝ)≤o ∧ o≤(427/100:ℝ) := ho
        simpa only [Contains,Rat.cast_div,Rat.cast_ofNat] using bounds)
    obtain ⟨pos,u⟩ := of_decide_eq_true h
    exact (r.owner_sound good.1 pos hx).trans (by exact_mod_cast u)
  · intro a hx m mid
    cases he : Exact.Certificate.CompactStream.parse code (readTable 22) with
    | none => simp [he] at tree
    | some f =>
      have bounds : (126/100:ℝ)≤a.T ∧ a.T≤(427/100:ℝ) := a.t_range
      have inside : Contains ⟨126/100,427/100⟩ a.T := by
        simpa only [Contains,Rat.cast_div,Rat.cast_ofNat] using bounds
      exact r.verifyTable_sound good f (by simpa [he] using tree) a inside hx m mid

end
end DiskCovering.N26.Lower.Residual.Star.EarArc
