module

public import DiskCovering.N26.Lower.Residual.StarGroupCells

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.GroupCircle

open DiskCovering.Exact.Interval DiskCovering.N26.Lower.Residual.Star.Envelope DiskCovering.N26.Lower.Residual.Star.Six
open scoped Classical BigOperators
noncomputable section

def top : Table → ℚ
  | .leaf v => v/100000
  | .split a b => max (top a) (top b)

def Price.wideTest (r : Price) (t : Bounds) (v : ℚ) : Bool :=
  decide (r.group=0 ∨ 4+r.base.hi<t.lo) ||
    wideCheck r.base.β r.base.γ r.base.lo r.base.hi t v

def Price.wideTree (r : Price) : Table → ℚ → ℚ → Bool
  | .leaf v,l,h => r.wideTest ⟨l,h⟩ (v/100000)
  | .split a b,l,h => r.wideTree a l ((l+h)/2) && r.wideTree b ((l+h)/2) h

def Price.covered (r : Price) (s : Source) (v : ℚ) : Prop :=
  (r.group:ℝ)*wideMass (r.base.β:ℝ) (r.base.γ:ℝ) s.O s.delta (s.X^2)≤(r.group:ℝ)*(v:ℝ)

private theorem Price.covered_mono (r : Price) (good : r.good) (s : Source) {u v : ℚ}
    (small : r.covered s u) (le : u≤v) : r.covered s v :=
  small.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by exact_mod_cast good.2.2.1))

theorem Price.wideTree_sound (r : Price) (good : r.good) (f : Table) {l h : ℚ}
    (ok : r.wideTree f l h=true) (s : Source) (ho : Contains ⟨l,h⟩ s.O)
    (hx : s.X∈Set.Icc (r.base.lo:ℝ) (r.base.hi:ℝ)) : r.covered s (top f) := by
  induction f generalizing l h with
  | leaf v =>
    have v0 : 0≤(v/100000:ℚ) := by positivity
    have positive : (0:ℝ)≤r.group := by exact_mod_cast good.2.2.1
    rcases Bool.or_eq_true_iff.mp ok with short|tree
    · rcases of_decide_eq_true short with zero|no
      · simp [Price.covered,zero]
      · have o : (4:ℝ)+(r.base.hi:ℝ)<(l:ℝ) := by exact_mod_cast no
        have far : 4<s.delta := by linarith only [ho.1,(abs_le.mp s.projectedOwner).2,hx.2,o]
        have h : 1≤wideCos s.delta := by
          have p : 0<s.delta := by linarith
          apply (le_div_iff₀ (by positivity : 0<2*s.delta)).2
          nlinarith only [mul_nonneg (by linarith : 0≤s.delta-4) (by linarith : 0≤s.delta+2)]
        have z := Real.sqrt_eq_zero_of_nonpos (show 1-wideCos s.delta^2≤0 by
          nlinarith only [mul_self_le_mul_self zero_le_one h])
        simp only [Price.covered,wideMass,Real.arccos_of_one_le h,z,zero_mul,add_zero,mul_zero]
        exact mul_nonneg positive (by dsimp [top]; positivity)
    · apply mul_le_mul_of_nonneg_left _ positive
      have h : (r.base.hi:ℝ)≤(E:ℝ) := by exact_mod_cast good.1.2.2.1
      have cap : (r.base.hi:ℝ)≤s.O := by norm_num [E] at h; linarith only [h,s.o_range.1]
      exact wideCheck_sound good.2.1 good.1.2.2.2.1.le good.1.1 tree ho hx cap s.projectedOwner s.separation v0
  | split a b ia ib =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    by_cases c : s.O≤(((l+h)/2:ℚ):ℝ)
    · exact r.covered_mono good s (ia left ⟨ho.1,c⟩) (le_max_left _ _)
    · exact r.covered_mono good s (ib right ⟨le_of_not_ge c,ho.2⟩) (le_max_right _ _)

def Price.scan (r : Price) (t : Bounds) (v : ℚ) : Table → ℚ → ℚ → Bool
  | .leaf w,l,h => smallTree (r.cell t v (w/100000)) 21 l h
  | .split a b,l,h => r.cell t v (max (top a) (top b)) l h ||
    (r.scan t v a l ((l+h)/2) && r.scan t v b ((l+h)/2) h)

theorem Price.scan_sound (r : Price) (good : r.good) {t : Bounds} {v : ℚ} (f : Table) {l h : ℚ}
    (ow : r.wideTree f l h=true) (ok : r.scan t v f l h=true) (s : Source)
    (ht : Contains t s.T) (ho : Contains ⟨l,h⟩ s.O) (hx : s.X∈Set.Icc (r.base.lo:ℝ) (r.base.hi:ℝ))
    (star : s.near=true → r.base.star s.toAssociation≤(v:ℝ)) : r.cost s≤(r.limit s.role:ℝ) := by
  induction f generalizing l h with
  | leaf n =>
    have wide := r.wideTree_sound good (.leaf n) ow s ho hx
    refine (smallTree_sound (P:=fun x => x=s.O → r.cost s≤(r.limit s.role:ℝ)) ?_ ok ho) rfl
    intro low high test x bounds eq
    subst x
    exact r.cell_sound good (o:=⟨low,high⟩) test s ht bounds hx star wide
  | split a b ia ib =>
    rcases Bool.or_eq_true_iff.mp ok with accepted|sub
    · exact r.cell_sound good (o:=⟨l,h⟩) accepted s ht ho hx star (r.wideTree_sound good (.split a b) ow s ho hx)
    · obtain ⟨wl,wr⟩ := Bool.and_eq_true_iff.mp ow
      obtain ⟨sl,sr⟩ := Bool.and_eq_true_iff.mp sub
      by_cases c : s.O≤(((l+h)/2:ℚ):ℝ)
      · exact ia wl sl ⟨ho.1,c⟩
      · exact ib wr sr ⟨le_of_not_ge c,ho.2⟩

def Price.verifyTrees (r : Price) (owners : Table) : Table → ℚ → ℚ → Bool
  | .leaf w,l,h =>
    (decide (2+r.base.hi<l) || DiskCovering.N26.Lower.Residual.Star.Six.starCheck r.base.β r.base.γ r.base.lo r.base.hi ⟨l,h⟩ (w/100000)) &&
      r.scan ⟨l,h⟩ (w/100000) owners (326/100) (427/100)
  | .split a b,l,h =>
    r.verifyTrees owners a l ((l+h)/2) && r.verifyTrees owners b ((l+h)/2) h

theorem Price.verifyTrees_sound (r : Price) (good : r.good) (owners : Table)
    (ow : r.wideTree owners (326/100) (427/100)=true) (f : Table) {l h : ℚ} (ok : r.verifyTrees owners f l h=true)
    (s : Source) (ht : Contains ⟨l,h⟩ s.T) (hx : s.X∈Set.Icc (r.base.lo:ℝ) (r.base.hi:ℝ)) :
    r.cost s≤(r.limit s.role:ℝ) := by
  induction f generalizing l h with
  | leaf v =>
    obtain ⟨st,sc⟩ := Bool.and_eq_true_iff.mp ok
    refine r.scan_sound good owners ow sc s ht (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using s.o_range) hx ?_
    intro hn
    rcases Bool.or_eq_true_iff.mp st with far|tree
    · have bad : 2+(r.base.hi:ℝ)<(l:ℝ) := by exact_mod_cast of_decide_eq_true far
      linarith only [(s.bridge hn).2,(abs_le.mp s.projected).2,hx.2,ht.1,bad]
    · rw [Six.Row.star,ite_eq_left hn]
      exact DiskCovering.N26.Lower.Residual.Star.Six.starCheck_sound good.1.2.2.2.1.le good.1.1 tree s.toAssociation ht hx hn
  | split a b ia ib =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    by_cases c : s.T≤(((l+h)/2:ℚ):ℝ)
    · exact ia left ⟨ht.1,c⟩
    · exact ib right ⟨le_of_not_ge c,ht.2⟩

def Price.verify (r : Price) (o s : Exact.Certificate.CompactStream.Payload) : Bool :=
  decide r.good && r.base.unusedCheck &&
  match Exact.Certificate.CompactStream.parse o (readTable 22),Exact.Certificate.CompactStream.parse s (readTable 22) with
  | some owners,some shells =>
    r.wideTree owners (326/100) (427/100) && r.verifyTrees owners shells (126/100) (427/100)
  | _,_ => false

theorem Price.verified (r : Price) {o s : Exact.Certificate.CompactStream.Payload} (ok : r.verify o s=true) :
    r.good ∧ (∀ O : ℝ,O∈Set.Icc (326/100:ℝ) (427/100) → r.base.owner O≤(r.base.unused:ℝ)) ∧
    ∀ a : Source,a.X∈Set.Icc (r.base.lo:ℝ) (r.base.hi:ℝ) → r.cost a≤(r.limit a.role:ℝ) := by
  simp only [Price.verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hp,un⟩,tree⟩ := ok
  refine ⟨hp,?_,?_⟩
  · intro O bounds
    apply smallTree_sound (P:=fun x => r.base.owner x≤(r.base.unused:ℝ)) (fun ck x hx => ?_) un
      (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using bounds)
    obtain ⟨pos,lim⟩ := of_decide_eq_true ck
    exact (r.base.owner_sound hp.1 pos hx).trans (by exact_mod_cast lim)
  · intro a hx
    cases wo : Exact.Certificate.CompactStream.parse o (readTable 22) with
    | none => simp [wo] at tree
    | some owners =>
      cases ws : Exact.Certificate.CompactStream.parse s (readTable 22) with
      | none => simp [wo,ws] at tree
      | some shells =>
        have v : r.wideTree owners (326/100) (427/100)=true ∧
            r.verifyTrees owners shells (126/100) (427/100)=true := by simpa [wo,ws] using tree
        exact r.verifyTrees_sound hp owners v.1 shells v.2 a
          (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using a.t_range) hx

end
end DiskCovering.N26.Lower.Residual.Star.GroupCircle
