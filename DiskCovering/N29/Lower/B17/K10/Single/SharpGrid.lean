module

public import DiskCovering.N29.Lower.B17.K10.Single.Outer
public import DiskCovering.N29.Lower.B17.K10.Single.SharpData
meta import DiskCovering.N29.Lower.B17.K10.Single.Outer
meta import DiskCovering.N29.Lower.B17.K10.Single.SharpData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSharp
open DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide Exact.Interval
open scoped Classical

abbrev Idx:=Fin 2048
def cut (i:Nat):ℚ:=ownerRange.lo+(ownerRange.hi-ownerRange.lo)*(i:ℚ)^2/2048^2
def rectangle (l h:Nat):Bounds:=⟨cut l,cut h⟩
def cell (i:Idx):Bounds:=rectangle i.val (i.val+1)
def u (i:Nat):ℤ:=potentials.getD (2*i) 0
def v (i:Nat):ℤ:=potentials.getD (2*i+1) 0
def ordinary:ℤ := -2330550
def bridge:ℤ := -3042604

structure Caps where
  uh : ℤ
  ul : ℤ
  vh : ℤ
  vl : ℤ
def caps (a:Nat):Nat→Caps
  | 0=>⟨0,1000000,0,1000000⟩
  | w+1=>let c:=caps a w;let x:=u (a+w);let y:=v (a+w)
          ⟨max c.uh x,min c.ul x,max c.vh y,min c.vl y⟩
def demand (b:Bool) (a c:Caps):ℤ:=
  if b then bridge-a.vl-c.vl else ordinary+max (max a.uh c.uh) (max (a.vh-c.ul) (c.vh-a.ul))
def charge (b:Bool) (i j:Idx):ℤ:=
  demand b ⟨u i.val,u i.val,v i.val,v i.val⟩ ⟨u j.val,u j.val,v j.val,v j.val⟩

theorem wall (a w i:Nat) (lo:a≤ i) (hi:i<a+w) :
    let c:=caps a w;c.ul≤u i ∧ u i≤c.uh ∧ c.vl≤v i ∧ v i≤c.vh := by
  induction w with
  | zero=>omega
  | succ k ih=>
    by_cases last:i=a+k
    · subst i;exact ⟨min_le_right _ _,le_max_right _ _,min_le_right _ _,le_max_right _ _⟩
    · obtain ⟨ul,uh,vl,vh⟩:=ih (by omega)
      exact ⟨(min_le_left _ _).trans ul,uh.trans (le_max_left _ _),
        (min_le_left _ _).trans vl,vh.trans (le_max_left _ _)⟩

theorem billed (b:Bool) (i j:Idx) {a A c C:Nat} (lo:a≤ i.val) (hi:i.val<A) (ly:c≤j.val) (hy:j.val<C) :
    charge b i j≤demand b (caps a (A-a)) (caps c (C-c)) := by
  obtain ⟨ul,uh,vl,vh⟩:=wall a (A-a) i.val lo (by omega)
  obtain ⟨ll,lh,rl,rh⟩:=wall c (C-c) j.val ly (by omega)
  cases b <;> simp only [charge,demand,Bool.false_eq_true,ite_false,ite_true]
  · exact add_le_add (le_refl ordinary) (max_le_max (max_le_max uh lh) (max_le_max (sub_le_sub vh ll) (sub_le_sub rh ul)))
  · omega

def leaf (jump : Bool) (a b : Bounds) (need : ℤ) (l h : Nat) : Prop :=
  (jump=false ∧ DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false a+DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false b<tick l) ∨
    4<(zz a b (part l h)).lo ∨
    (safe a b cost (part l h) ∧ trunc need≤net a b cost (part l h))
instance (j a b w l h) : Decidable (leaf j a b w l h) := by unfold leaf;infer_instance

def ranges (j : Bool) (a b : Bounds) (w : ℤ) (l h : Nat) : Nat→Bool
  | 0=>decide (leaf j a b w l h)
  | k+1=>decide (leaf j a b w l h) || (ranges j a b w l ((l+h)/2) k && ranges j a b w ((l+h)/2) h k)

def priced (j:Bool) (a b:Bounds) (w:ℤ) :=
  (!j && decide (w≤ordinary)) || ((DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.good false a && DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.good false b && decide (0<a.lo ∧ 0<b.lo)) &&
    ranges j a b w 0 8192 13)

def walk (b:Bool) (a A c C:Nat):Nat→Bool
  | 0=>priced b (rectangle a A) (rectangle c C) (demand b (caps a (A-a)) (caps c (C-c)))
  | k+1=>priced b (rectangle a A) (rectangle c C) (demand b (caps a (A-a)) (caps c (C-c))) ||
    (if C-c≤A-a then
      walk b a ((a+A)/2) c C k && walk b ((a+A)/2) A c C k
    else walk b a A c ((c+C)/2) k && walk b a A ((c+C)/2) C k)

@[noinline] private def tickVec : Vector ℚ 8193 :=
  Vector.ofFn (fun i : Fin 8193 => tick i.val)

private def dyadicBounds (id : Nat) : Nat × Nat :=
  if id ≤ 1 then (0, 2048) else
    let p := dyadicBounds (id / 2)
    let m := (p.1 + p.2) / 2
    if id % 2 = 0 then (p.1, m) else (m, p.2)

private theorem dyadicBounds_left {id : Nat} (h : 1 ≤ id) :
    dyadicBounds (2 * id) = ((dyadicBounds id).1, ((dyadicBounds id).1 + (dyadicBounds id).2) / 2) := by
  conv_lhs => rw [dyadicBounds]
  have h1 : ¬ (2 * id ≤ 1) := by omega
  have h2 : (2 * id) / 2 = id := by omega
  have h3 : (2 * id) % 2 = 0 := by omega
  simp [h1, h2, h3]

private theorem dyadicBounds_right {id : Nat} (h : 1 ≤ id) :
    dyadicBounds (2 * id + 1) = (((dyadicBounds id).1 + (dyadicBounds id).2) / 2, (dyadicBounds id).2) := by
  conv_lhs => rw [dyadicBounds]
  have h1 : ¬ (2 * id + 1 ≤ 1) := by omega
  have h2 : (2 * id + 1) / 2 = id := by omega
  simp [h1, h2]

private structure NodeInfo where
  rect : Bounds
  goodOk : Bool
  ang : ℚ
  cap : Caps

private def mkNodeInfo (lo hi : Nat) : NodeInfo :=
  let r := rectangle lo hi
  ⟨r, DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.good false r && decide (0 < r.lo), DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false r, caps lo (hi - lo)⟩

@[noinline] private def dyadicVec : Vector NodeInfo 4096 :=
  Vector.ofFn (fun id : Fin 4096 =>
    let (lo, hi) := dyadicBounds id.val
    mkNodeInfo lo hi)

private def leafFast (j : Bool) (abDiff ab2 : Bounds)
    (abProd : ℚ) (abPos : Bool) (angSum needQ : ℚ) (l h : Nat)
    (hl : l ≤ 8192) (hh : h ≤ 8192) : Bool :=
  if !j && decide (angSum < tickVec[l]) then true
  else
    let pl := points[l]
    let ph := points[h]
    let zBox := addBounds abDiff (mulBounds ab2 ⟨1 - pl.2.1, 1 - ph.2.2⟩)
    if decide (4 < zBox.lo) then true
    else if abPos then
      let pk := peak zBox
      let pk4 := 4 * pk - pk ^ 2
      let ur1 := upperRoot pk
      let ur2 := upperRoot pk4
      decide (0 ≤ ur1) && decide (pk ≤ ur1 ^ 2) &&
      decide (0 ≤ ur2) && decide (pk4 ≤ ur2 ^ 2) &&
      decide (needQ ≤ abProd * ph.1 - cost * tickVec[h] - (ur1 / 2 + ur2 / 4))
    else false

private theorem leafCore_eq (j : Bool) (ra rb : Bounds) (angSum needQ tl th : ℚ) (pl ph : Triple) :
    (if !j && decide (angSum < tl) then true
     else
       let zBox := addBounds (mulBounds (gap ra rb) (gap ra rb)) (mulBounds (scaleBounds (mulBounds ra rb) 2) ⟨1 - pl.2.1, 1 - ph.2.2⟩)
       if decide (4 < zBox.lo) then true
       else if decide (0 ≤ ra.lo ∧ 0 ≤ rb.lo ∧ ra.lo * rb.lo / 2 ≤ cost) then
         let pk := peak zBox
         let pk4 := 4 * pk - pk ^ 2
         let ur1 := upperRoot pk
         let ur2 := upperRoot pk4
         decide (0 ≤ ur1) && decide (pk ≤ ur1 ^ 2) &&
         decide (0 ≤ ur2) && decide (pk4 ≤ ur2 ^ 2) &&
         decide (needQ ≤ ra.lo * rb.lo / 2 * ph.1 - cost * th - (ur1 / 2 + ur2 / 4))
       else false) = true ↔
    (j = false ∧ angSum < tl) ∨
      4 < (zz ra rb ⟨tl, th, ph.1, pl.2.1, ph.2.2⟩).lo ∨
      (safe ra rb cost ⟨tl, th, ph.1, pl.2.1, ph.2.2⟩ ∧ needQ ≤ net ra rb cost ⟨tl, th, ph.1, pl.2.1, ph.2.2⟩) := by
  dsimp only
  have hzz : zz ra rb ⟨tl, th, ph.1, pl.2.1, ph.2.2⟩ =
      addBounds (mulBounds (gap ra rb) (gap ra rb))
        (mulBounds (scaleBounds (mulBounds ra rb) 2) ⟨1 - pl.2.1, 1 - ph.2.2⟩) := rfl
  unfold safe squareOK net roof
  dsimp only
  rw [hzz]
  by_cases h1 : (!j && decide (angSum < tl)) = true
  · rw [ite_eq_left h1]
    obtain ⟨hj, ha⟩ := Bool.and_eq_true_iff.mp h1
    have hjf : j = false := by cases j <;> simp_all
    exact ⟨fun _ => Or.inl ⟨hjf, of_decide_eq_true ha⟩, fun _ => rfl⟩
  · rw [ite_eq_right h1]
    have h1p : ¬(j = false ∧ angSum < tl) := by rintro ⟨rfl, ha⟩; exact h1 (by simp [ha])
    set zBox := addBounds (mulBounds (gap ra rb) (gap ra rb))
      (mulBounds (scaleBounds (mulBounds ra rb) 2) ⟨1 - pl.2.1, 1 - ph.2.2⟩)
    by_cases h2 : decide (4 < zBox.lo) = true
    · rw [ite_eq_left h2]
      exact ⟨fun _ => Or.inr (Or.inl (of_decide_eq_true h2)), fun _ => rfl⟩
    · rw [ite_eq_right h2]
      have h2p : ¬(4 < zBox.lo) := fun ha => h2 (decide_eq_true ha)
      by_cases h3 : decide (0 ≤ ra.lo ∧ 0 ≤ rb.lo ∧ ra.lo * rb.lo / 2 ≤ cost) = true
      · rw [ite_eq_left h3]
        obtain ⟨hr1, hr2, hr3⟩ := of_decide_eq_true h3
        simp only [Bool.and_eq_true, decide_eq_true_eq, h1p, h2p, false_or, true_and, hr1, hr2, hr3]
        exact ⟨fun ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ => ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩,
               fun ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩ => ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩⟩
      · rw [ite_eq_right h3]
        have h3p : ¬(0 ≤ ra.lo ∧ 0 ≤ rb.lo ∧ ra.lo * rb.lo / 2 ≤ cost) :=
          fun ha => h3 (decide_eq_true ha)
        simp only [h1p, h2p, false_or, Bool.false_eq_true, false_iff]
        rintro ⟨⟨hr1, hr2, hr3, _⟩, _⟩
        exact h3p ⟨hr1, hr2, hr3⟩

private theorem leafFast_eq (j : Bool) (ra rb : Bounds) (w : ℤ) (l h : Nat)
    (hl : l ≤ 8192) (hh : h ≤ 8192) :
    leafFast j (mulBounds (gap ra rb) (gap ra rb)) (scaleBounds (mulBounds ra rb) 2)
      (ra.lo * rb.lo / 2) (decide (0 ≤ ra.lo ∧ 0 ≤ rb.lo ∧ ra.lo * rb.lo / 2 ≤ cost))
      (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false ra + DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false rb) (trunc w) l h hl hh
    = decide (leaf j ra rb w l h) := by
  have htl : tickVec[l] = tick l := by simp only [tickVec, Vector.getElem_ofFn]
  have hth : tickVec[h] = tick h := by simp only [tickVec, Vector.getElem_ofFn]
  have hget (pts : Vector Triple 8193) (k : Nat) (hk : k < 8193) :
      pts[k] = pts.get ⟨k % 8193, Nat.mod_lt _ (by decide)⟩ := by
    have hm : k % 8193 = k := Nat.mod_eq_of_lt hk
    simp only [hm]
    rfl
  have hpl : points[l] = lookup l := hget points l (by omega)
  have hph : points[h] = lookup h := hget points h (by omega)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  unfold leafFast leaf part
  dsimp only
  rw [htl, hth, hpl, hph]
  exact leafCore_eq j ra rb
    (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false ra +
      DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false rb)
    (trunc w) (tick l) (tick h) (lookup l) (lookup h)

private def rangesFast (j : Bool) (abDiff ab2 : Bounds) (abProd : ℚ) (abPos : Bool)
    (angSum needQ : ℚ) (l h : Nat) (hl : l ≤ 8192) (hh : h ≤ 8192) : Nat → Bool
  | 0 => leafFast j abDiff ab2 abProd abPos angSum needQ l h hl hh
  | k + 1 =>
    leafFast j abDiff ab2 abProd abPos angSum needQ l h hl hh ||
      (rangesFast j abDiff ab2 abProd abPos angSum needQ l ((l + h) / 2) hl (by omega) k &&
       rangesFast j abDiff ab2 abProd abPos angSum needQ ((l + h) / 2) h (by omega) hh k)

private theorem rangesFast_eq (j : Bool) (ra rb : Bounds) (w : ℤ)
    (l h : Nat) (hl : l ≤ 8192) (hh : h ≤ 8192) (k : Nat) :
    rangesFast j (mulBounds (gap ra rb) (gap ra rb)) (scaleBounds (mulBounds ra rb) 2)
      (ra.lo * rb.lo / 2) (decide (0 ≤ ra.lo ∧ 0 ≤ rb.lo ∧ ra.lo * rb.lo / 2 ≤ cost))
      (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false ra + DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false rb) (trunc w) l h hl hh k
    = ranges j ra rb w l h k := by
  induction k generalizing l h with
  | zero => exact leafFast_eq j ra rb w l h hl hh
  | succ k ih =>
    unfold rangesFast ranges
    rw [leafFast_eq j ra rb w l h hl hh, ih l ((l + h) / 2) hl (by omega), ih ((l + h) / 2) h (by omega) hh]

private def pricedInfo (j : Bool) (na nc : NodeInfo) : Bool :=
  let w := demand j na.cap nc.cap
  (!j && decide (w ≤ ordinary)) ||
    ((na.goodOk && nc.goodOk) &&
      let ra := na.rect
      let rc := nc.rect
      let abProd := ra.lo * rc.lo / 2
      let abPos := decide (0 ≤ ra.lo ∧ 0 ≤ rc.lo ∧ abProd ≤ cost)
      rangesFast j (mulBounds (gap ra rc) (gap ra rc)) (scaleBounds (mulBounds ra rc) 2)
        abProd abPos (na.ang + nc.ang) (trunc w) 0 8192 (by decide) (by decide) 13)

private theorem pricedInfo_eq (j : Bool) (a A c C : Nat) :
    pricedInfo j (mkNodeInfo a A) (mkNodeInfo c C) =
      priced j (rectangle a A) (rectangle c C) (demand j (caps a (A - a)) (caps c (C - c))) := by
  unfold pricedInfo priced mkNodeInfo
  dsimp only
  rw [rangesFast_eq]
  have hbool :
      ((DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.good false (rectangle a A) && decide (0 < (rectangle a A).lo)) &&
        (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.good false (rectangle c C) && decide (0 < (rectangle c C).lo))) =
      (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.good false (rectangle a A) && DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.good false (rectangle c C) &&
        decide (0 < (rectangle a A).lo ∧ 0 < (rectangle c C).lo)) := by
    cases DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.good false (rectangle a A) <;> cases DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.good false (rectangle c C) <;>
      by_cases ha : 0 < (rectangle a A).lo <;> by_cases hc : 0 < (rectangle c C).lo <;> simp_all
  rw [hbool]

private def walkHeap (b : Bool) (idA a A idC c C : Nat) (k : Nat) : Bool :=
  if hA : idA < 4096 then
    if hC : idC < 4096 then
      let na := dyadicVec[idA]
      let nc := dyadicVec[idC]
      match k with
      | 0 => pricedInfo b na nc
      | k + 1 =>
        pricedInfo b na nc ||
          if C - c ≤ A - a then
            if 2 * idA + 1 < 4096 then
              walkHeap b (2 * idA) a ((a + A) / 2) idC c C k &&
              walkHeap b (2 * idA + 1) ((a + A) / 2) A idC c C k
            else walk b a ((a + A) / 2) c C k && walk b ((a + A) / 2) A c C k
          else
            if 2 * idC + 1 < 4096 then
              walkHeap b idA a A (2 * idC) c ((c + C) / 2) k &&
              walkHeap b idA a A (2 * idC + 1) ((c + C) / 2) C k
            else walk b a A c ((c + C) / 2) k && walk b a A ((c + C) / 2) C k
    else walk b a A c C k
  else walk b a A c C k

private theorem walkHeap_eq (b : Bool) (idA a A idC c C k : Nat)
    (h1A : 1 ≤ idA) (h1C : 1 ≤ idC)
    (hbA : dyadicBounds idA = (a, A)) (hbC : dyadicBounds idC = (c, C)) :
    walkHeap b idA a A idC c C k = walk b a A c C k := by
  induction k generalizing idA a A idC c C with
  | zero =>
    unfold walkHeap walk
    by_cases hA : idA < 4096
    · by_cases hC : idC < 4096
      · rw [dite_eq_left hA, dite_eq_left hC]
        simp only [dyadicVec, Vector.getElem_ofFn, hbA, hbC]
        exact pricedInfo_eq b a A c C
      · simp [hA, hC]
    · simp [hA]
  | succ k ih =>
    conv_lhs => rw [walkHeap]
    by_cases hA : idA < 4096
    · by_cases hC : idC < 4096
      · rw [dite_eq_left hA, dite_eq_left hC]
        conv_rhs => rw [walk]
        dsimp only
        have hp : pricedInfo b dyadicVec[idA] dyadicVec[idC] =
            priced b (rectangle a A) (rectangle c C) (demand b (caps a (A - a)) (caps c (C - c))) := by
          simp only [dyadicVec, Vector.getElem_ofFn, hbA, hbC]
          exact pricedInfo_eq b a A c C
        rw [hp]
        split_ifs with hle h2A h2C
        · have hlA := dyadicBounds_left h1A
          have hrA := dyadicBounds_right h1A
          rw [hbA] at hlA hrA
          rw [ih (2 * idA) a ((a + A) / 2) idC c C (by omega) h1C hlA hbC,
              ih (2 * idA + 1) ((a + A) / 2) A idC c C (by omega) h1C hrA hbC]
        · rfl
        · have hlC := dyadicBounds_left h1C
          have hrC := dyadicBounds_right h1C
          rw [hbC] at hlC hrC
          rw [ih idA a A (2 * idC) c ((c + C) / 2) h1A (by omega) hbA hlC,
              ih idA a A (2 * idC + 1) ((c + C) / 2) C h1A (by omega) hbA hrC]
        · rfl
      · simp [hA, hC]
    · simp [hA]

private def findId (lo hi targetLo targetHi id depth : Nat) : Nat :=
  if id < 4096 && decide (lo = targetLo ∧ hi = targetHi) then id
  else match depth with
  | 0 => 0
  | d + 1 =>
    if 2 * id + 1 < 4096 then
      let m := (lo + hi) / 2
      if targetHi ≤ m then findId lo m targetLo targetHi (2 * id) d
      else if m ≤ targetLo then findId m hi targetLo targetHi (2 * id + 1) d
      else 0
    else 0

private theorem findId_sound (lo hi targetLo targetHi id depth res : Nat)
    (h1 : 1 ≤ id) (hb : dyadicBounds id = (lo, hi))
    (hf : findId lo hi targetLo targetHi id depth = res) (hne : res ≠ 0) :
    1 ≤ res ∧ dyadicBounds res = (targetLo, targetHi) := by
  induction depth generalizing lo hi id with
  | zero =>
    unfold findId at hf
    dsimp only at hf
    split_ifs at hf with h
    · obtain ⟨_, heq⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true heq
      subst res
      exact ⟨h1, hb⟩
    · exact absurd hf.symm hne
  | succ d ih =>
    unfold findId at hf
    dsimp only at hf
    split_ifs at hf with h h2 hle hm
    · obtain ⟨_, heq⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true heq
      subst res
      exact ⟨h1, hb⟩
    · have hl := dyadicBounds_left h1; rw [hb] at hl
      exact ih lo ((lo + hi) / 2) (2 * id) (by omega) hl hf
    · have hr := dyadicBounds_right h1; rw [hb] at hr
      exact ih ((lo + hi) / 2) hi (2 * id + 1) (by omega) hr hf
    · exact absurd hf.symm hne
    · exact absurd hf.symm hne

@[no_expose] def walkFast (b : Bool) (a A c C k : Nat) : Bool :=
  let idA := findId 0 2048 a A 1 11
  let idC := findId 0 2048 c C 1 11
  if idA = 0 || idC = 0 then walk b a A c C k
  else walkHeap b idA a A idC c C k

@[csimp] theorem walk_eq_fast : @walk = @walkFast := by
  funext b a A c C k
  unfold walkFast
  dsimp only
  split_ifs with h
  · rfl
  · have hA0 : findId 0 2048 a A 1 11 ≠ 0 := by intro e; simp [e] at h
    have hC0 : findId 0 2048 c C 1 11 ≠ 0 := by intro e; simp [e] at h
    have hb1 : dyadicBounds 1 = (0, 2048) := by simp [dyadicBounds]
    obtain ⟨h1A, hbA⟩ := findId_sound 0 2048 a A 1 11 _ (by decide) hb1 rfl hA0
    obtain ⟨h1C, hbC⟩ := findId_sound 0 2048 c C 1 11 _ (by decide) hb1 rfl hC0
    exact (walkHeap_eq b _ a A _ c C k h1A h1C hbA hbC).symm

def Receipt (b:Bool) (i j:Idx) := ∃ a A c C:Nat, a≤ i.val ∧ i.val<A ∧ c≤j.val ∧ j.val<C ∧
  let w:=demand b (caps a (A-a)) (caps c (C-c))
  charge b i j≤w ∧ priced b (rectangle a A) (rectangle c C) w=true

theorem walk_sound {b:Bool} {i j:Idx} {a A c C k:Nat} (ok:walk b a A c C k=true)
    (l:a≤ i.val) (h:i.val<A) (m:c≤j.val) (n:j.val<C) : Receipt b i j:=by
  induction k generalizing a A c C with
  | zero=>exact ⟨a,A,c,C,l,h,m,n,billed b i j l h m n,ok⟩
  | succ k ih=>
    rcases Bool.or_eq_true_iff.mp ok with own|children
    · exact ⟨a,A,c,C,l,h,m,n,billed b i j l h m n,own⟩
    · by_cases split:C-c≤A-a
      · rw [ite_eq_left split] at children
        obtain ⟨lc,rc⟩:=Bool.and_eq_true_iff.mp children
        by_cases x:i.val<(a+A)/2
        · exact ih lc l x m n
        · exact ih rc (by omega) h m n
      · rw [ite_eq_right split] at children
        obtain ⟨lc,rc⟩:=Bool.and_eq_true_iff.mp children
        by_cases x:j.val<(c+C)/2
        · exact ih lc l h m x
        · exact ih rc l h (by omega) n

noncomputable section
theorem cover {x : ℝ} (hx : Contains ownerRange x) : ∃ i : Idx,Contains (cell i) x := by
  by_contra missing
  have below (k : Nat) : k<2048 → (cut (k+1):ℝ)<x := by
    induction k with
    | zero => intro hk;by_contra! above
              have left : (cut 0:ℝ)≤x := by simpa [cut] using hx.1
              exact missing ⟨0,left,above⟩
    | succ k ih => intro hk;by_contra! above
                   exact missing ⟨⟨k+1,hk⟩,(ih (by omega)).le,above⟩
  have stop:=below 2047 (by decide)
  have eq : cut 2048=ownerRange.hi:=by unfold cut;ring
  rw [show 2047+1=2048 by decide,eq] at stop
  exact (not_lt_of_ge hx.2) stop

theorem contains {x:ℝ} {i:Idx} (h:Contains (cell i) x) {a A:Nat} (lo:a≤ i.val) (hi:i.val<A) :
    Contains (rectangle a A) x:=by
  have mono : Monotone cut:=by
    intro l r le;unfold cut
    have pos : 0≤ownerRange.hi-ownerRange.lo:=by native_decide
    have lr : (l:ℚ)≤(r:ℚ) := by exact_mod_cast le
    have sq : (l:ℚ)^2≤(r:ℚ)^2 := pow_le_pow_left₀ (by positivity) lr 2
    exact add_le_add (le_refl ownerRange.lo)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sq pos) (by positivity))
  exact ⟨(show (cut a:ℝ)≤(cut i.val:ℝ) by exact_mod_cast mono lo).trans h.1,
    h.2.trans (show (cut (i.val+1):ℝ)≤(cut A:ℝ) by exact_mod_cast mono hi)⟩

theorem ranges_sound {a b : Bounds} (ag:DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.good false a=true) (bg:DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.good false b=true) (ap:0<a.lo) (bp:0<b.lo) {j : Bool} {w : ℤ} {x y t z : ℝ}
    (lx : Contains a x) (ly : Contains b y)
    (turn : j=false → t≤DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit false x+DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit false y)
    (id : z=(x-y)^2+2*x*y*(1-Real.cos t)) (low : 0≤z) (high : z≤4)
    {l h : Nat} (lh : l≤h) (hu : h≤8192) (rng : (tick l:ℝ)≤t ∧ t≤(tick h:ℝ))
    (k : Nat) (ok : ranges j a b w l h k=true) :
    (trunc w:ℝ)≤x*y/2*Real.sin t-(cost:ℝ)*t-capacity z := by
  have one {l h : Nat} (lh : l≤h) (hu : h≤8192) (rng : (tick l:ℝ)≤t ∧ t≤(tick h:ℝ))
      (cert : leaf j a b w l h) : (trunc w:ℝ)≤x*y/2*Real.sin t-(cost:ℝ)*t-capacity z := by
    rcases cert with ⟨plain,empty⟩|impossible|⟨safe,bill⟩
    · have angles:=add_le_add (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound ag ap lx) (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound bg bp ly)
      have bad : ((DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false a:ℝ)+(DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false b:ℝ))<(tick l:ℝ) := by exact_mod_cast empty
      exact (not_lt_of_ge ((rng.1.trans (turn plain)).trans angles) bad).elim
    · have bounds:=enclosed lx ly rng lh hu id
      have bad : (4:ℝ)<((zz a b (part l h)).lo:ℝ):=by exact_mod_cast impossible
      exact (not_lt_of_ge (bounds.1.trans high) bad).elim
    · exact (show (trunc w:ℝ)≤(net a b cost (part l h):ℝ) by exact_mod_cast bill).trans
        (net_sound (part l h) (validPart lh hu) safe lx ly rng id low high)
  induction k generalizing l h with
  | zero=>exact one lh hu rng (of_decide_eq_true ok)
  | succ k ih=>
    rcases Bool.or_eq_true_iff.mp ok with done|sub
    · exact one lh hu rng (of_decide_eq_true done)
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp sub
    rcases le_total t (tick ((l+h)/2):ℝ) with lft|rgt
    · exact ih (by omega) (by omega) ⟨rng.1,lft⟩ left
    · exact ih (by omega) hu ⟨rgt,rng.2⟩ right

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSharp
