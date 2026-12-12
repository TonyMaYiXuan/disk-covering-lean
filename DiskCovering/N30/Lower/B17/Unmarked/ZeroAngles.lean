module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths
public import DiskCovering.N30.Lower.B17.Rings.RingTurns
public import DiskCovering.Exact.Root.IntegerDifferenceClosure
public import DiskCovering.Geometry.FiniteComplex.FiniteRodArc
meta import DiskCovering.N30.Lower.B17.Rings.RingTurns
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Leaves.K9.LeafNineMount Leaves.K9.LeafNineTariff DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.OwnerWindows Exact.Root.IntegerDifferenceClosure
open scoped BigOperators

def wrap (a b : Fin 17) : ℚ:=if b<a then 1 else 0
def delta (a b : Fin 17) : ℚ:=if a=b then 1 else 0
noncomputable def gaps (x : Fin 17→ℝ) (i : Fin 17):=x (i+1)-x i+(wrap i (i+1):ℝ)
def use (a b j : Fin 17) : ℚ := if (j-a).val<(b-a).val then 1 else 0
def seam (a b : Fin 17) : Int := if b<a then 1 else 0
def scale : Int := 1000000
def gapTicks : Int := 69967
def ticks : LengthBand → Int | .four=>143634 | .six=>226961 | .eight=>337280

private theorem identities : ∀a b : Fin 17,
    ((∑j,use a b j*wrap j (j+1))=(seam a b:ℚ)) ∧
    (∑j,use a b j)=((b-a).val:ℚ) ∧
    ∀j,use a b (j-1)-use a b j=delta j b-delta j a := by native_decide

noncomputable section

private theorem arc (x : Fin 17→ℝ) (a b : Fin 17) :
    (∑j,(use a b j:ℝ)*gaps x j)=x b-x a+seam a b := by
  have coef (j : Fin 17) : (use a b (j-1):ℝ)-(use a b j:ℝ)=(delta j b:ℝ)-(delta j a:ℝ):=by
    exact_mod_cast (identities a b).2.2 j
  have shift : (∑ j : Fin 17,(use a b j:ℝ)*x (j+1))=∑j : Fin 17,(use a b (j-1):ℝ)*x j:=by
    simpa using Equiv.sum_comp (Equiv.addRight (1:Fin 17)) (fun j=>(use a b (j-1):ℝ)*x j)
  have w : (∑j,(use a b j:ℝ)*(wrap j (j+1):ℝ))=(seam a b:ℝ):=by exact_mod_cast (identities a b).1
  simp only [gaps,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,shift,w]
  congr 1
  rw [←Finset.sum_sub_distrib]
  simp_rw [←sub_mul,coef,sub_mul]
  rw [Finset.sum_sub_distrib]
  simp [delta,apply_ite (Rat.cast (K:=ℝ))]

theorem bounds (x : Fin 17→ℝ) (pos : ∀i,0≤gaps x i)
    (cap : ∀i,gaps x i≤(maxTurn:ℝ)) (a b : Fin 17) :
    0≤x b-x a+seam a b ∧ x b-x a+seam a b≤(b-a).val*(69967/1000000:ℝ) := by
  have h (j : Fin 17) : 0≤(use a b j:ℝ):=by unfold use;split <;> norm_num
  have exactsum : (∑j,(use a b j:ℝ))=((b-a).val:ℝ):=by exact_mod_cast (identities a b).2.1
  rw [←arc]
  refine ⟨Finset.sum_nonneg (fun j _=>mul_nonneg (h j) (pos j)),?_⟩
  calc
    _≤∑j,(use a b j:ℝ)*(69967/1000000:ℝ):=Finset.sum_le_sum (fun j _=>
      mul_le_mul_of_nonneg_left ((cap j).trans (by norm_num [maxTurn])) (h j))
    _=_:=by rw [←Finset.sum_mul,exactsum]

end

def coarse (a b : Fin 17) : Int := (b-a).val*gapTicks

def enabled (edges : List Leaves.K9.LeafNineTariff.Edge) (a b : Fin 17) (k : LengthBand) :=
  decide (coarse a b+ticks k<scale ∧ b.val∈DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.reach edges a.val k.steps)

def limit (edges : List Leaves.K9.LeafNineTariff.Edge) (a b : Fin 17) (k : LengthBand) :=
  if enabled edges a b k then ticks k else coarse a b

def raw (edges : List Leaves.K9.LeafNineTariff.Edge) (a b : Fin 17) :=
  min (min (coarse a b) (min (limit edges a b .four) (min (limit edges a b .six) (limit edges a b .eight)))-seam a b*scale)
    (seam b a*scale)

def initReach : Array Nat :=
  Array.ofFn fun v : Fin 88 => if v.val < 17 then 1 <<< v.val else 0

def relaxEdge (prev cur : Array Nat) (e : Leaves.K9.LeafNineTariff.Edge) : Array Nat :=
  if e.1 < 88 && e.2 < 88 then
    let mu := prev.getD e.1 0
    let mv := prev.getD e.2 0
    let c1 := cur.setIfInBounds e.1 (cur.getD e.1 0 ||| mv)
    c1.setIfInBounds e.2 (c1.getD e.2 0 ||| mu)
  else cur

def stepReach (fs : List Leaves.K9.LeafNineTariff.Edge) (prev : Array Nat) : Array Nat :=
  fs.foldl (relaxEdge prev) prev

def reachMasks (fs : List Leaves.K9.LeafNineTariff.Edge) : Array Nat × Array Nat × Array Nat :=
  let r1 := stepReach fs initReach
  let r2 := stepReach fs r1
  let r3 := stepReach fs r2
  let r4 := stepReach fs r3
  let r5 := stepReach fs r4
  let r6 := stepReach fs r5
  let r7 := stepReach fs r6
  let r8 := stepReach fs r7
  (r4, r6, r8)

private theorem getD_setIfInBounds_zero (a : Array Nat) (i j v : Nat) :
    (a.setIfInBounds i v).getD j 0 = if i < a.size ∧ j = i then v else a.getD j 0 := by
  by_cases hi : i < a.size
  · by_cases hji : j = i
    · subst hji
      simp [Array.getD_eq_getD_getElem?, Array.setIfInBounds, hi]
    · by_cases hj : j < a.size
      · simp [Array.getD_eq_getD_getElem?, Array.setIfInBounds, hi, hj, hji, Ne.symm hji]
      · simp [Array.getD_eq_getD_getElem?, Array.setIfInBounds, hi, hj, hji]
  · simp [Array.getD_eq_getD_getElem?, Array.setIfInBounds, hi]

private theorem mem_next_of_mem {fs : List Leaves.K9.LeafNineTariff.Edge} {u v : Nat}
    (h : (u, v) ∈ fs ∨ (v, u) ∈ fs) :
    v ∈ DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.next fs u := by
  rw [DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.next, List.mem_toFinset, List.mem_filterMap]
  rcases h with h1 | h2
  · exact ⟨(u, v), h1, by simp⟩
  · refine ⟨(v, u), h2, ?_⟩
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]

private theorem reach_step_mem {fs : List Leaves.K9.LeafNineTariff.Edge} {a u v d : Nat}
    (hu : u ∈ DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.reach fs a d)
    (he : (u, v) ∈ fs ∨ (v, u) ∈ fs) :
    v ∈ DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.reach fs a (d + 1) := by
  rw [DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.reach]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, mem_next_of_mem he⟩)

private theorem reach_mono {fs : List Leaves.K9.LeafNineTariff.Edge} {a v d : Nat}
    (h : v ∈ DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.reach fs a d) :
    v ∈ DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.reach fs a (d + 1) := by
  rw [DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.reach]
  exact Finset.mem_union_left _ h

private def ReachSound (fs : List Leaves.K9.LeafNineTariff.Edge) (d : Nat) (arr : Array Nat) : Prop :=
  ∀ (v : Nat) (a : Fin 17), (arr.getD v 0).testBit a.val = true →
    v ∈ DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.reach fs a.val d

private theorem initReach_sound (fs : List Leaves.K9.LeafNineTariff.Edge) :
    ReachSound fs 0 initReach := by
  intro v a h
  by_cases hv : v < 88
  · simp only [initReach, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hv, dite_true, Option.getD_some] at h
    split_ifs at h with hv17
    · rw [Nat.testBit_shiftLeft] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hsub : a.val - v = 0 := by
        have h1 := h.2
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1
        exact h1
      have heq : v = a.val := by omega
      subst heq
      simp [DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.reach]
    · simp at h
  · simp [initReach, Array.getD_eq_getD_getElem?, hv] at h

private theorem relaxEdge_sound {fs : List Leaves.K9.LeafNineTariff.Edge} {d : Nat}
    {prev cur : Array Nat} (hprev : ReachSound fs d prev) (hcur : ReachSound fs (d + 1) cur)
    {e : Leaves.K9.LeafNineTariff.Edge} (he : e ∈ fs) :
    ReachSound fs (d + 1) (relaxEdge prev cur e) := by
  intro v a h
  unfold relaxEdge at h
  split_ifs at h with hlt
  · rw [getD_setIfInBounds_zero] at h
    split_ifs at h with h2
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with hc1 | hmu
      · rw [getD_setIfInBounds_zero] at hc1
        split_ifs at hc1 with h1
        · rw [Nat.testBit_or, Bool.or_eq_true] at hc1
          rcases hc1 with hc0 | hmv
          · exact hcur v a (by rw [h2.2, h1.2]; exact hc0)
          · have hmem := hprev e.2 a hmv
            rw [h2.2, h1.2]
            exact reach_step_mem hmem (Or.inr he)
        · exact hcur v a (h2.2 ▸ hc1)
      · have hmem := hprev e.1 a hmu
        rw [h2.2]
        exact reach_step_mem hmem (Or.inl he)
    · rw [getD_setIfInBounds_zero] at h
      split_ifs at h with h1
      · rw [Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with hc0 | hmv
        · exact hcur v a (h1.2 ▸ hc0)
        · have hmem := hprev e.2 a hmv
          rw [h1.2]
          exact reach_step_mem hmem (Or.inr he)
      · exact hcur v a h
  · exact hcur v a h

private theorem stepReach_sound {fs : List Leaves.K9.LeafNineTariff.Edge} {d : Nat}
    {prev : Array Nat} (hprev : ReachSound fs d prev) :
    ReachSound fs (d + 1) (stepReach fs prev) := by
  have haux : ∀ (es : List Leaves.K9.LeafNineTariff.Edge) (cur : Array Nat),
      (∀ e ∈ es, e ∈ fs) → ReachSound fs (d + 1) cur →
      ReachSound fs (d + 1) (es.foldl (relaxEdge prev) cur) := by
    intro es
    induction es with
    | nil => intro cur _ hcur; exact hcur
    | cons e es ih =>
      intro cur hsub hcur
      simp only [List.foldl_cons]
      exact ih _ (fun x hx => hsub x (List.mem_cons_of_mem e hx))
        (relaxEdge_sound hprev hcur (hsub e List.mem_cons_self))
  exact haux fs prev (fun _ h => h) (fun v a hv => reach_mono (hprev v a hv))

def matrixFlat (fs : List Leaves.K9.LeafNineTariff.Edge) : Array Int :=
  let (r4, r6, r8) := reachMasks fs
  Array.ofFn fun idx : Fin 289 =>
    let a : Fin 17 := ⟨idx.val / 17, by omega⟩
    let b : Fin 17 := ⟨idx.val % 17, by omega⟩
    let c := coarse a b
    let l4 := if c + ticks .four < scale && (r4.getD b.val 0).testBit a.val then ticks .four else c
    let l6 := if c + ticks .six < scale && (r6.getD b.val 0).testBit a.val then ticks .six else c
    let l8 := if c + ticks .eight < scale && (r8.getD b.val 0).testBit a.val then ticks .eight else c
    min (min c (min l4 (min l6 l8)) - seam a b * scale) (seam b a * scale)

def flatGet (M : Array Int) (a b : Fin 17) : Int :=
  M.getD (a.val * 17 + b.val) scale

def flatRelax (M : Array Int) (k : Fin 17) : Array Int :=
  let kBase := k.val * 17
  Array.ofFn fun idx : Fin 289 =>
    let i := idx.val / 17
    let j := idx.val % 17
    min (M.getD idx.val scale) (M.getD (i * 17 + k.val) scale + M.getD (kBase + j) scale)

def flatCloseFrom (M : Array Int) : Nat → Array Int
  | 0 => M
  | k + 1 =>
    if h : k < 17 then flatCloseFrom (flatRelax M ⟨k, h⟩) k
    else M

def closedFlat (fs : List Leaves.K9.LeafNineTariff.Edge) : Array Int :=
  flatCloseFrom (matrixFlat fs) 17

def closed (fs : List Leaves.K9.LeafNineTariff.Edge) : Array (Array Int) :=
  let M := closedFlat fs
  matrixOfFn fun a b : Fin 17 => flatGet M a b

def flatDiagNonneg (M : Array Int) : Bool :=
  (List.finRange 17).all fun i => decide (0 ≤ flatGet M i i)

def flatPossibleGo (M : Array Int) : Nat → Bool
  | 0 => flatDiagNonneg M
  | k + 1 =>
    if h : k < 17 then
      let M' := flatRelax M ⟨k, h⟩
      flatDiagNonneg M' && flatPossibleGo M' k
    else flatDiagNonneg M

def possible (edges : List Leaves.K9.LeafNineTariff.Edge) : Bool :=
  flatPossibleGo (matrixFlat edges) 17

private theorem flatGet_ofFn (f : Fin 289 → Int) (a b : Fin 17) :
    flatGet (Array.ofFn f) a b = f ⟨a.val * 17 + b.val, by omega⟩ := by
  have hlt : a.val * 17 + b.val < 289 := by omega
  simp [flatGet, Array.getD, Array.size_ofFn, hlt]

private theorem flatRelax_sound {M : Array Int} {angle : Fin 17 → ℝ}
    (hM : ∀ a b : Fin 17, angle b - angle a ≤ (flatGet M a b : ℝ)) (k : Fin 17) :
    ∀ a b : Fin 17, angle b - angle a ≤ (flatGet (flatRelax M k) a b : ℝ) := by
  intro a b
  unfold flatRelax
  rw [flatGet_ofFn]
  have hdiv : (a.val * 17 + b.val) / 17 = a.val := by omega
  have hmod : (a.val * 17 + b.val) % 17 = b.val := by omega
  simp only [hdiv, hmod, Int.cast_min, Int.cast_add, le_min_iff]
  refine ⟨hM a b, ?_⟩
  have h1 := hM a k
  have h2 := hM k b
  dsimp [flatGet] at h1 h2
  linarith only [h1, h2]

private theorem flatCloseFrom_sound {M : Array Int} {angle : Fin 17 → ℝ} (k : Nat)
    (hM : ∀ a b : Fin 17, angle b - angle a ≤ (flatGet M a b : ℝ)) :
    ∀ a b : Fin 17, angle b - angle a ≤ (flatGet (flatCloseFrom M k) a b : ℝ) := by
  induction k generalizing M with
  | zero => exact hM
  | succ k ih =>
    unfold flatCloseFrom
    split_ifs with hk
    · exact ih (flatRelax_sound hM ⟨k, hk⟩)
    · exact hM

private theorem flatPossibleGo_sound {M : Array Int} {angle : Fin 17 → ℝ} (k : Nat)
    (hM : ∀ a b : Fin 17, angle b - angle a ≤ (flatGet M a b : ℝ)) :
    flatPossibleGo M k = true := by
  have hdiag : ∀ N : Array Int, (∀ a b : Fin 17, angle b - angle a ≤ (flatGet N a b : ℝ)) →
      flatDiagNonneg N = true := by
    intro N hN
    apply List.all_eq_true.mpr
    intro i _
    apply decide_eq_true
    have hi := hN i i
    rw [sub_self] at hi
    exact_mod_cast hi
  induction k generalizing M with
  | zero => exact hdiag M hM
  | succ k ih =>
    unfold flatPossibleGo
    split_ifs with hk
    · have hM' := flatRelax_sound hM ⟨k, hk⟩
      exact Bool.and_eq_true_iff.mpr ⟨hdiag _ hM', ih hM'⟩
    · exact hdiag M hM

noncomputable section

theorem phases {n : ℕ} (D : RadialStrictVoronoiCover n radius) (hb : D.B=17)
    {y : Source} (C : Chart D hb y) : ∃x : Fin 17→ℝ,
      (∀j,point D hb C (node j.val)=boundaryPoint (x j)) ∧
      (∀j,0≤gaps x j) ∧ (∀j,gaps x j≤(maxTurn:ℝ)):=by
  let a:=C.start
  let s:=if C.back then a-1 else a
  let u:=Classification.OwnerRealizations.turn D hb
  let x:=Rings.RingTurns.lift u s C.back
  have pins (i : Fin 17) : pinIndex D hb C.start C.back i=(Rings.RingTurns.phaseIndex s C.back i).cast hb.symm:=by
    apply congrArg (Fin.cast hb.symm)
    cases b:C.back <;> simp only [Rings.RingTurns.phaseIndex,s,a,b,Bool.false_eq_true,ite_false,ite_true]
    abel
  have bound (i : Fin 17) : 0≤gaps x i ∧ gaps x i≤(maxTurn:ℝ):=by
    have eq:gaps x i=Classification.OwnerRealizations.gap x i:=by
      by_cases h:i+1 < i <;> simp [gaps,wrap,Classification.OwnerRealizations.gap,h]
    rw [eq,show Classification.OwnerRealizations.gap x i=_ from Rings.RingTurns.lift_gap u s i C.back]
    exact Classification.OwnerRealizations.gap_bounds D hb (by decide) (D.rho_lt.trans radius_lt_upperRadius) _
  refine ⟨x,?_,fun i=>(bound i).1,fun i=>(bound i).2⟩
  intro i
  rw [pin D hb C i,pins]
  change Leaves.K9.LeafNineMount.mirror C.back (Real.cos (2*Real.pi*u (Rings.RingTurns.phaseIndex s C.back i)),Real.sin (2*Real.pi*u (Rings.RingTurns.phaseIndex s C.back i)))=_
  cases b:C.back <;> simp only [x,Rings.RingTurns.lift,b,Bool.false_eq_true,ite_false,ite_true]
  all_goals
    unfold Rings.RingTurns.seam
    split_ifs <;> simp [Leaves.K9.LeafNineMount.mirror,boundaryPoint,mul_add,Real.cos_add_two_pi,Real.sin_add_two_pi]

private theorem frame_base (fs : List Leaves.K9.LeafNineTariff.Edge) (z : Fin 88→Point)
    (rods : ∀e∈fs,sqDist (z (node e.1)) (z (node e.2))≤(U:ℝ)^2)
    (x : Fin 17→ℝ) (pin : ∀i,z (node i.val)=boundaryPoint (x i)) (positive : ∀i,0≤gaps x i)
    (maximum : ∀i,gaps x i≤(maxTurn:ℝ)) :
    ∀a b : Fin 17, x b * 1000000 - x a * 1000000 ≤ (flatGet (matrixFlat fs) a b : ℝ) := by
  have allowed (a b : Fin 17) (k : LengthBand) :
      (x b-x a+seam a b)*1000000≤(limit fs a b k:ℝ):=by
    have bound:=bounds x positive maximum a b
    unfold limit
    split
    next h=>
      obtain ⟨small,seen⟩:=of_decide_eq_true (show enabled fs a b k=true from h)
      have close:=DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.distance fs (fun i=>z (node i)) (U:ℝ) (by norm_num [U]) rods a.val k.steps b.val seen
      change length (vsub (z (node a.val)) (z (node b.val)))≤(k.steps:ℝ)*(U:ℝ) at close
      let endTurn:=x b+(seam a b:ℝ)
      have shift : boundaryPoint endTurn=boundaryPoint (x b):=by
        dsimp [endTurn,seam];split <;> simp [boundaryPoint_period_one]
      have number : (k.cap:ℝ)=(ticks k:ℝ)/1000000:=by cases k <;> norm_num [Classification.OwnerWindows.LengthBand.cap,ticks]
      have good : (0:ℝ)≤k.cap ∧ (k.cap:ℝ)≤1/2:=by cases k <;> norm_num [Classification.OwnerWindows.LengthBand.cap]
      have size : ((b-a).val:ℝ)*69967+(ticks k:ℝ)<1000000:=by exact_mod_cast small
      have turn0 : 0≤endTurn-x a:=by dsimp [endTurn];linarith only [bound.1]
      have turnhi : endTurn-x a<1-(k.cap:ℝ):=by dsimp [endTurn];rw [number];linarith only [bound.2,size]
      have dist : length (vsub (boundaryPoint (x a)) (boundaryPoint endTurn))≤(k.steps:ℝ)*(U:ℝ):=by
        rw [shift,←pin,←pin];exact close
      have arc' := DiskCovering.Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length k.steps upperRadius (k.cap:ℝ) (U:ℝ) (x a) endTurn
        good.1 good.2 (le_rfl : (U:ℝ)≤upperRadius) turn0 (by linarith [good.1]) turnhi dist (margin k)
      dsimp [endTurn] at arc'
      rw [number] at arc'
      linarith only [arc']
    next _=>
      dsimp [coarse,gapTicks]
      push_cast
      linarith only [bound.2]
  have hs0 : ReachSound fs 0 initReach := initReach_sound fs
  have hs1 := stepReach_sound hs0
  have hs2 := stepReach_sound hs1
  have hs3 := stepReach_sound hs2
  have hs4 := stepReach_sound hs3
  have hs5 := stepReach_sound hs4
  have hs6 := stepReach_sound hs5
  have hs7 := stepReach_sound hs6
  have hs8 := stepReach_sound hs7
  intro a b
  have coarseBound := (bounds x positive maximum a b).2
  have overall : (x b - x a + seam a b) * 1000000 ≤ (coarse a b : ℝ) := by
    dsimp [coarse, gapTicks]; push_cast; linarith only [coarseBound]
  have stepBound (k : LengthBand) (arr : Array Nat) (harr : ReachSound fs k.steps arr) :
      (x b - x a + seam a b) * 1000000 ≤
        ((if coarse a b + ticks k < scale && (arr.getD b.val 0).testBit a.val then ticks k else coarse a b : Int) : ℝ) := by
    split_ifs with hcond
    · obtain ⟨hsm, hbit⟩ := Bool.and_eq_true_iff.mp hcond
      have hmem : b.val ∈ DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.reach fs a.val k.steps := harr b.val a hbit
      have hen : enabled fs a b k = true := decide_eq_true ⟨of_decide_eq_true hsm, hmem⟩
      have hlim := allowed a b k
      simp only [limit, hen, ite_true] at hlim
      exact hlim
    · exact overall
  unfold matrixFlat
  dsimp only [reachMasks]
  rw [flatGet_ofFn]
  have hdiv : (a.val * 17 + b.val) / 17 = a.val := by omega
  have hmod : (a.val * 17 + b.val) % 17 = b.val := by omega
  have haFin : (⟨(a.val * 17 + b.val) / 17, by omega⟩ : Fin 17) = a := Fin.ext hdiv
  have hbFin : (⟨(a.val * 17 + b.val) % 17, by omega⟩ : Fin 17) = b := Fin.ext hmod
  have h4 := stepBound .four _ hs4
  have h6 := stepBound .six _ hs6
  have h8 := stepBound .eight _ hs8
  have hmin := le_min overall (le_min h4 (le_min h6 h8))
  simp only [hdiv, hmod, Int.cast_min, Int.cast_sub, Int.cast_mul]
  change x b * 1000000 - x a * 1000000 ≤
    min (_ - (seam a b : ℝ) * (scale : ℝ)) ((seam b a : ℝ) * (scale : ℝ))
  apply le_min
  · have hsc : (scale : ℝ) = 1000000 := by norm_num [scale]
    rw [hsc]
    linarith only [hmin]
  · have hba := (bounds x positive maximum b a).1
    have hsc : (scale : ℝ) = 1000000 := by norm_num [scale]
    rw [hsc]
    linarith only [hba]

theorem frame_bounds (fs : List Leaves.K9.LeafNineTariff.Edge) (z : Fin 88→Point)
    (rods : ∀e∈fs,sqDist (z (node e.1)) (z (node e.2))≤(U:ℝ)^2)
    (x : Fin 17→ℝ) (pin : ∀i,z (node i.val)=boundaryPoint (x i)) (positive : ∀i,0≤gaps x i)
    (maximum : ∀i,gaps x i≤(maxTurn:ℝ)) :
    ∀a b : Fin 17,(x b-x a)*1000000≤(matrixGet scale (closed fs) a b:ℝ):=by
  have hbase := frame_base fs z rods x pin positive maximum
  have hcl := flatCloseFrom_sound 17 hbase
  intro a b
  unfold closed closedFlat
  rw [matrixOfFn_get]
  have h := hcl a b
  linarith only [h]

theorem physical {n : ℕ} (D : RadialStrictVoronoiCover n radius) (hb : D.B=17)
    {s : Source} (C : Chart D hb s) (small : D.rho≤(U:ℝ)) :
    ∃x : Fin 17→ℝ,(∀i,point D hb C (node i.val)=boundaryPoint (x i)) ∧
      (∀i,0≤gaps x i) ∧ (∀i,gaps x i≤(maxTurn:ℝ)) ∧
      ∀a b : Fin 17,(x b-x a)*1000000≤(matrixGet scale (closed s.edges) a b:ℝ):=by
  obtain ⟨x,pin,pos,hi⟩:=phases D hb C
  exact ⟨x,pin,pos,hi,frame_bounds _ _ (fun _ m=>rods D hb C small m) x pin pos hi⟩

theorem necessary {n : ℕ} (D : RadialStrictVoronoiCover n radius) (hb : D.B=17)
    {s : Source} (C : Chart D hb s) (small : D.rho≤(U:ℝ)) : possible s.edges=true:=by
  obtain ⟨x,pin,pos,hi⟩:=phases D hb C
  exact flatPossibleGo_sound 17 (frame_base s.edges (fun i=>point D hb C i) (fun _ m=>rods D hb C small m) x pin pos hi)

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles
