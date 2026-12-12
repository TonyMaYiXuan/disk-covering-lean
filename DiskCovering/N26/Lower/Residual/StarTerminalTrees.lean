module

public import DiskCovering.N26.Lower.Residual.StarTerminalCells

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.Terminal

open DiskCovering.Exact.Interval DiskCovering.N26.Lower.Residual.Star.Envelope DiskCovering.N26.Lower.Residual.Star.Six DiskCovering.N26.Lower.Residual.Star.GroupCircle
open scoped Classical BigOperators
noncomputable section

def Tariff.scan (r : Tariff) (t : Bounds) (v : ℚ) : Table → ℚ → ℚ → Bool
  | .leaf w,l,h => smallTree (r.cell t v (w/100000)) 21 l h
  | .split a b,l,h => r.cell t v (max (top a) (top b)) l h ||
    (r.scan t v a l ((l+h)/2) && r.scan t v b ((l+h)/2) h)

theorem Tariff.scan_sound (r : Tariff) (good : r.good) {t : Bounds} {v : ℚ} (f : Table) {l h : ℚ}
    (ow : r.wideTree f l h=true) (ok : r.scan t v f l h=true) (s : Position)
    (ht : Contains t s.T) (ho : Contains ⟨l,h⟩ s.O) (hx : s.X∈Set.Icc (r.base.lo:ℝ) (r.base.hi:ℝ))
    (star : s.near=true → r.base.star s.toAssociation≤(v:ℝ)) : r.cost s≤(r.cap s:ℝ) := by
  induction f generalizing l h with
  | leaf n =>
    have wide := r.wideTree_sound good (.leaf n) ow s.toSource ho hx
    refine (smallTree_sound (P:=fun x => x=s.O → r.cost s≤(r.cap s:ℝ)) ?_ ok ho) rfl
    intro low high test x bounds eq
    subst x
    exact r.cell_sound good (o:=⟨low,high⟩) test s ht bounds hx star wide
  | split a b ia ib =>
    rcases Bool.or_eq_true_iff.mp ok with accepted|sub
    · exact r.cell_sound good (o:=⟨l,h⟩) accepted s ht ho hx star (r.wideTree_sound good (.split a b) ow s.toSource ho hx)
    · obtain ⟨wl,wr⟩ := Bool.and_eq_true_iff.mp ow
      obtain ⟨sl,sr⟩ := Bool.and_eq_true_iff.mp sub
      by_cases c : s.O≤(((l+h)/2:ℚ):ℝ)
      · exact ia wl sl ⟨ho.1,c⟩
      · exact ib wr sr ⟨le_of_not_ge c,ho.2⟩

def Tariff.verifyTrees (r : Tariff) (owners : Table) : Table → ℚ → ℚ → Bool
  | .leaf w,l,h =>
    (decide (2+r.base.hi<l) || DiskCovering.N26.Lower.Residual.Star.Six.starCheck r.base.β r.base.γ r.base.lo r.base.hi ⟨l,h⟩ (w/100000)) &&
      r.scan ⟨l,h⟩ (w/100000) owners (326/100) (427/100)
  | .split a b,l,h =>
    r.verifyTrees owners a l ((l+h)/2) && r.verifyTrees owners b ((l+h)/2) h

theorem Tariff.verifyTrees_sound (r : Tariff) (good : r.good) (owners : Table)
    (ow : r.wideTree owners (326/100) (427/100)=true) (f : Table) {l h : ℚ} (ok : r.verifyTrees owners f l h=true)
    (s : Position) (ht : Contains ⟨l,h⟩ s.T) (hx : s.X∈Set.Icc (r.base.lo:ℝ) (r.base.hi:ℝ)) :
    r.cost s≤(r.cap s:ℝ) := by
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

def Tariff.verify (r : Tariff) (o s : Exact.Certificate.CompactStream.Payload) : Bool :=
  decide r.good && r.base.unusedCheck &&
  match Exact.Certificate.CompactStream.parse o (readTable 22),Exact.Certificate.CompactStream.parse s (readTable 22) with
  | some owners,some shells =>
    r.wideTree owners (326/100) (427/100) && r.verifyTrees owners shells (126/100) (427/100)
  | _,_ => false

theorem Tariff.verified (r : Tariff) {o s : Exact.Certificate.CompactStream.Payload} (ok : r.verify o s=true) :
    r.good ∧ (∀ O : ℝ,O∈Set.Icc (326/100:ℝ) (427/100) → r.base.owner O≤(r.base.unused:ℝ)) ∧
    ∀ a : Position,a.X∈Set.Icc (r.base.lo:ℝ) (r.base.hi:ℝ) → r.cost a≤(r.cap a:ℝ) := by
  simp only [Tariff.verify,Bool.and_eq_true,decide_eq_true_eq] at ok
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

def Tariff.limitAt {k : ℕ} (r : Tariff) (a b : Fin k → Bool) (mid j : Fin k) (d : Bool) : ℚ :=
  if b j && decide (slot j d=mid) then r.middle else r.limit (role a b j d)

def Tariff.ceiling {k : ℕ} (r : Tariff) (a b : Fin k → Bool) (mid : Fin k) : ℚ :=
  10*r.base.unused+(∑ i,(r.limitAt a b mid i false+r.limitAt a b mid i true))/2

def Tariff.gap {k : ℕ} (r : Tariff) (a b : Fin k → Bool) (mid : Fin k) : Prop :=
  r.ceiling a b mid<Six.Row.piLo*(r.base.total+r.group)

instance {k : ℕ} (r : Tariff) (a b : Fin k → Bool) (mid : Fin k) : Decidable (r.gap a b mid) := by
  unfold Tariff.gap; infer_instance

end
end DiskCovering.N26.Lower.Residual.Star.Terminal
