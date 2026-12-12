module

public import DiskCovering.N29.Lower.B17.Bridge.Dynamics
meta import DiskCovering.N29.Lower.B17.Bridge.Dynamics

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear K10.Classification.SeventeenTen.BridgeChain
open scoped BigOperators Classical

/-- The true complement in circular order starts at B, ends at A, and is
split into the two opposite directed suffixes used by original_floors. -/
def keptStarts (S T : Finset Slot) := K11.Classification.SeventeenEleven.Ear.Many.kept S \ (links T).image Prod.fst
def order (S T : Finset Slot) (a : Slot) (t : Fin 6) : List Slot :=
  (List.ofFn (fun j : Slot => finish a t+j)).filter (fun i => decide (i∈keptStarts S T))
def rightHalf (S T : Finset Slot) (a : Slot) (t : Fin 6) :=
  let v := order S T a t
  v.take ((v.length+1)/2)
def leftHalf (S T : Finset Slot) (a : Slot) (t : Fin 6) :=
  let v := order S T a t
  (v.drop ((v.length+1)/2)).reverse

def occurrences (j : Slot) : List Slot→ℕ
  | [] => 0
  | i::v => occurrences j v+(if i=j then 1 else 0)

def Describes (S T : Finset Slot) (a : Slot) (t : Fin 6) : Prop :=
  let l := leftHalf S T a t
  let r := rightHalf S T a t
  let e := ears S l+ears S r
  follows S true a l=true ∧ follows S false (finish a t) r=true ∧ e<3 ∧
    l.length=(17-t.val-e)/2 ∧ r.length=(17-t.val-e+1)/2 ∧
    ∀ j : Slot,occurrences j l+occurrences j r=if j∈keptStarts S T then 1 else 0
instance (S T : Finset Slot) (a : Slot) (t : Fin 6) : Decidable (Describes S T a t) := by unfold Describes;infer_instance

def allWords (k : Fin 3) := decide (∀ S∈(Finset.univ : Finset Slot).powersetCard k.val,S⊆K11.Classification.SeventeenEleven.Ear.Many.kept S →
  ∀ (a : Slot) (t : Fin 6),t.val≤3 → ∀ T∈(window a t.val).powerset,Fits T a t →
    (∀ l∈links T,l.1∈K11.Classification.SeventeenEleven.Ear.Many.kept S ∧ l.2=K11.Classification.SeventeenEleven.Ear.Many.next S l.1) → Describes S T a t)

private def patT : Fin 5 → Fin 6
  | 0 => 2
  | 1 => 2
  | 2 => 3
  | 3 => 3
  | 4 => 3

private def patLinks (a : Slot) : Fin 5 → List (Slot × Slot)
  | 0 => [(a, a + 1), (a + 1, a + 2)]
  | 1 => [(a, a + 2)]
  | 2 => [(a, a + 1), (a + 1, a + 2), (a + 2, a + 3)]
  | 3 => [(a, a + 2), (a + 2, a + 3)]
  | 4 => [(a, a + 1), (a + 1, a + 3)]

private theorem window_pat :
    ∀ a : Slot,
      window a 2 = {a, a + 1, a + 2} ∧
      window a 3 = {a, a + 1, a + 2, a + 3} ∧
      links {a, a + 1, a + 2} = (patLinks a 0).toFinset ∧
      links {a, a + 2} = (patLinks a 1).toFinset ∧
      links {a, a + 1, a + 2, a + 3} = (patLinks a 2).toFinset ∧
      links {a, a + 2, a + 3} = (patLinks a 3).toFinset ∧
      links {a, a + 1, a + 3} = (patLinks a 4).toFinset := by native_decide

private theorem classify_fit (a : Slot) (t : Fin 6) (ht : t.val ≤ 3)
    (T : Finset Slot) (hfit : Fits T a t) :
    ∃ p : Fin 5, t = patT p ∧ links T = (patLinks a p).toFinset := by
  have hp := window_pat a
  have ha : a ∈ T := hfit.2.1
  have hfin : finish a t ∈ T := hfit.2.2.1
  have hsub : T ⊆ window a t.val := hfit.2.2.2.1
  have hskip := hfit.2.2.2.2.2.2.1
  have ht23 : t = 2 ∨ t = 3 := by
    rcases t with ⟨v, hv⟩
    have hlo : 2 ≤ v := hfit.1
    have hhi : v ≤ 3 := ht
    have : v = 2 ∨ v = 3 := by omega
    rcases this with rfl | rfl <;> simp
  rcases ht23 with rfl | rfl
  · have hw : window a (2 : Fin 6).val = {a, a + 1, a + 2} := hp.1
    have hfin' : a + 2 ∈ T := hfin
    rw [hw] at hsub
    by_cases h1 : a + 1 ∈ T
    · refine ⟨0, rfl, ?_⟩
      have hT : T = {a, a + 1, a + 2} := by
        ext x; constructor
        · intro hx; exact hsub hx
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      rw [hT]; exact hp.2.2.1
    · refine ⟨1, rfl, ?_⟩
      have hT : T = {a, a + 2} := by
        ext x; constructor
        · intro hx
          have := hsub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hx h1
          · exact Or.inr rfl
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
      rw [hT]; exact hp.2.2.2.1
  · have hw : window a (3 : Fin 6).val = {a, a + 1, a + 2, a + 3} := hp.2.1
    have hfin' : a + 3 ∈ T := hfin
    rw [hw] at hsub hskip
    by_cases h1 : a + 1 ∈ T <;> by_cases h2 : a + 2 ∈ T
    · refine ⟨2, rfl, ?_⟩
      have hT : T = {a, a + 1, a + 2, a + 3} := by
        ext x; constructor
        · intro hx; exact hsub hx
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
      rw [hT]; exact hp.2.2.2.2.1
    · refine ⟨4, rfl, ?_⟩
      have hT : T = {a, a + 1, a + 3} := by
        ext x; constructor
        · intro hx
          have := hsub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd hx h2
          · exact Or.inr (Or.inr rfl)
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      rw [hT]; exact hp.2.2.2.2.2.2
    · refine ⟨3, rfl, ?_⟩
      have hT : T = {a, a + 2, a + 3} := by
        ext x; constructor
        · intro hx
          have := hsub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hx h1
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      rw [hT]; exact hp.2.2.2.2.2.1
    · exfalso
      have hmem : a + 1 ∈ ({a, a + 1, a + 2, a + 3} : Finset Slot) \ T :=
        Finset.mem_sdiff.mpr ⟨by simp, h1⟩
      have hnext := (hskip (a + 1) hmem).2
      have h2eq : nextOwner (a + 1) = a + 2 := by
        simp only [nextOwner, add_assoc]; rfl
      rw [h2eq] at hnext
      exact h2 hnext

private def inList (s : List Slot) (i : Slot) : Bool := s.any (· == i)
private def keptFast (s : List Slot) (i : Slot) : Bool := !(inList s (i - 1))
private def nextFast (s : List Slot) (i : Slot) : Slot := if inList s i then i + 2 else i + 1
private def keptStartsFast (s : List Slot) (ls : List (Slot × Slot)) (i : Slot) : Bool :=
  keptFast s i && !(ls.any (fun l => l.1 == i))

private def followsFast (s : List Slot) (rev : Bool) (start : Slot) : List Slot → Bool
  | [] => true
  | i :: v =>
    let srcI := if rev then nextFast s i else i
    let dstI := if rev then i else nextFast s i
    (start == srcI) && followsFast s rev dstI v

private def earsFast (s : List Slot) : List Slot → ℕ
  | [] => 0
  | i :: v => earsFast s v + (if inList s i then 1 else 0)

private def checkOne (s : List Slot) (a : Slot) (p : Fin 5) : Bool :=
  let ls := patLinks a p
  if !(s.all (fun i => keptFast s i)) then true
  else if !(ls.all (fun l => keptFast s l.1 && (l.2 == nextFast s l.1))) then true
  else
    let ks := keptStartsFast s ls
    let t := patT p
    let v := (List.ofFn (fun j : Slot => finish a t + j)).filter ks
    let r := v.take ((v.length + 1) / 2)
    let l := (v.drop ((v.length + 1) / 2)).reverse
    let e := earsFast s l + earsFast s r
    followsFast s true a l &&
      followsFast s false (finish a t) r &&
      decide (e < 3) &&
      decide (l.length = (17 - t.val - e) / 2) &&
      decide (r.length = (17 - t.val - e + 1) / 2) &&
      (List.finRange 17).all (fun j =>
        decide (occurrences j l + occurrences j r = if ks j then 1 else 0))

private def checkAllFor (s : List Slot) : Bool :=
  (List.finRange 17).all (fun a => (List.finRange 5).all (fun p => checkOne s a p))

private theorem fast_no_ear : checkAllFor [] = true := by native_decide
private theorem fast_one_ear :
    (List.finRange 17).all (fun s0 => checkAllFor [s0]) = true := by native_decide
private theorem fast_two_ear :
    (List.finRange 17).all (fun s0 =>
      (List.finRange 17).all (fun s1 => if s0 < s1 then checkAllFor [s0, s1] else true)) = true := by
  native_decide

private theorem inList_eq_decide {s : List Slot} {S : Finset Slot}
    (hs : ∀ i, i ∈ s ↔ i ∈ S) (i : Slot) : inList s i = decide (i ∈ S) := by
  unfold inList
  by_cases h : i ∈ S
  · simp [h, (hs i).mpr h]
  · simp [h]
    intro x hx e
    exact h ((hs i).mp (e ▸ hx))

private theorem keptFast_eq_decide {s : List Slot} {S : Finset Slot}
    (hs : ∀ i, i ∈ s ↔ i ∈ S) (i : Slot) : keptFast s i = decide (i ∈ K11.Classification.SeventeenEleven.Ear.Many.kept S) := by
  have himg : i ∈ S.image tip ↔ i - 1 ∈ S := by
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      simpa [tip, nextOwner] using hj
    · intro h
      exact Finset.mem_image.mpr ⟨i - 1, h, by simp [tip, nextOwner]⟩
  have hkept : i ∈ K11.Classification.SeventeenEleven.Ear.Many.kept S ↔ i - 1 ∉ S := by
    simp [K11.Classification.SeventeenEleven.Ear.Many.kept, himg]
  rw [keptFast, inList_eq_decide hs]
  by_cases h : i - 1 ∈ S <;> simp [hkept, h]

private theorem nextFast_eq {s : List Slot} {S : Finset Slot}
    (hs : ∀ i, i ∈ s ↔ i ∈ S) (i : Slot) : nextFast s i = K11.Classification.SeventeenEleven.Ear.Many.next S i := by
  have h2 : nextOwner (tip i) = i + 2 := by
    simp only [nextOwner, tip, add_assoc]
    rfl
  rw [nextFast, K11.Classification.SeventeenEleven.Ear.Many.next, inList_eq_decide hs]
  by_cases h : i ∈ S
  · simp [h, h2]
  · simp [h, tip, nextOwner]

private theorem keptStartsFast_eq_decide {s : List Slot} {S T : Finset Slot} {ls : List (Slot × Slot)}
    (hs : ∀ i, i ∈ s ↔ i ∈ S) (hl : links T = ls.toFinset) (i : Slot) :
    keptStartsFast s ls i = decide (i ∈ keptStarts S T) := by
  have himg : i ∈ (links T).image Prod.fst ↔ ls.any (fun l => l.1 == i) = true := by
    rw [hl, Finset.mem_image]
    simp only [List.mem_toFinset, List.any_eq_true, beq_iff_eq]
  rw [keptStartsFast, keptFast_eq_decide hs]
  by_cases hk : i ∈ K11.Classification.SeventeenEleven.Ear.Many.kept S <;> by_cases hi : i ∈ (links T).image Prod.fst
  · have ha := himg.mp hi; simp [keptStarts, hk, hi, ha]
  · have ha : ls.any (fun l => l.1 == i) = false := Bool.eq_false_iff.mpr (fun h => hi (himg.mpr h))
    simp [keptStarts, hk, hi, ha]
  · have ha := himg.mp hi; simp [keptStarts, hk, hi, ha]
  · have ha : ls.any (fun l => l.1 == i) = false := Bool.eq_false_iff.mpr (fun h => hi (himg.mpr h))
    simp [keptStarts, hk, hi, ha]

private theorem followsFast_eq {s : List Slot} {S : Finset Slot}
    (hs : ∀ i, i ∈ s ↔ i ∈ S) (rev : Bool) (start : Slot) (v : List Slot) :
    followsFast s rev start v = follows S rev start v := by
  induction v generalizing start with
  | nil => rfl
  | cons i v ih =>
    simp only [followsFast, follows, src, dst, nextFast_eq hs, ih]
    by_cases h : start = if rev = true then K11.Classification.SeventeenEleven.Ear.Many.next S i else i <;> simp [h]

private theorem earsFast_eq {s : List Slot} {S : Finset Slot}
    (hs : ∀ i, i ∈ s ↔ i ∈ S) (v : List Slot) :
    earsFast s v = ears S v := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    simp only [earsFast, ears, count, inList_eq_decide hs, ih]

private theorem checkAllFor_sound {s : List Slot} {S : Finset Slot}
    (hs : ∀ i, i ∈ s ↔ i ∈ S) (hok : checkAllFor s = true) (hsub : S ⊆ K11.Classification.SeventeenEleven.Ear.Many.kept S)
    (a : Slot) (t : Fin 6) (ht : t.val ≤ 3) (T : Finset Slot)
    (hfit : Fits T a t) (hlinks : ∀ l ∈ links T, l.1 ∈ K11.Classification.SeventeenEleven.Ear.Many.kept S ∧ l.2 = K11.Classification.SeventeenEleven.Ear.Many.next S l.1) :
    Describes S T a t := by
  obtain ⟨p, rfl, hl⟩ := classify_fit a t ht T hfit
  have h1 : checkOne s a p = true := by
    have ha := List.all_eq_true.mp hok a (List.mem_finRange a)
    exact List.all_eq_true.mp ha p (List.mem_finRange p)
  have hsAll : s.all (fun i => keptFast s i) = true := by
    rw [List.all_eq_true]
    intro i hi
    rw [keptFast_eq_decide hs]
    exact decide_eq_true (hsub ((hs i).mp hi))
  have hlAll : (patLinks a p).all (fun l => keptFast s l.1 && (l.2 == nextFast s l.1)) = true := by
    rw [List.all_eq_true]
    intro l hmem
    have hm : l ∈ links T := by rw [hl]; exact List.mem_toFinset.mpr hmem
    obtain ⟨hk, hn⟩ := hlinks l hm
    rw [keptFast_eq_decide hs, nextFast_eq hs]
    simp [hk, hn]
  unfold checkOne at h1
  simp only [hsAll, hlAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
  have hks : keptStartsFast s (patLinks a p) = fun i => decide (i ∈ keptStarts S T) :=
    funext (keptStartsFast_eq_decide hs hl)
  have hord : (List.ofFn (fun j : Slot => finish a (patT p) + j)).filter (keptStartsFast s (patLinks a p)) =
      order S T a (patT p) := by
    simp only [order, hks]
  simp only [hord, followsFast_eq hs, earsFast_eq hs] at h1
  simp only [Bool.and_eq_true] at h1
  rcases h1 with ⟨⟨⟨⟨⟨hfL, hfR⟩, he⟩, hlenL⟩, hlenR⟩, hocc⟩
  refine ⟨hfL, hfR, of_decide_eq_true he, of_decide_eq_true hlenL, of_decide_eq_true hlenR, ?_⟩
  intro j
  have hj := of_decide_eq_true (List.all_eq_true.mp hocc j (List.mem_finRange j))
  rw [hks] at hj
  by_cases jm : j ∈ keptStarts S T <;> simpa [leftHalf, rightHalf, jm] using hj

private theorem allWords_of_forall (k : Fin 3)
    (h : ∀ S ∈ (Finset.univ : Finset Slot).powersetCard k.val, S ⊆ K11.Classification.SeventeenEleven.Ear.Many.kept S →
      ∀ (a : Slot) (t : Fin 6), t.val ≤ 3 → ∀ T ∈ (window a t.val).powerset, Fits T a t →
        (∀ l ∈ links T, l.1 ∈ K11.Classification.SeventeenEleven.Ear.Many.kept S ∧ l.2 = K11.Classification.SeventeenEleven.Ear.Many.next S l.1) → Describes S T a t) :
    allWords k = true := by
  unfold allWords
  exact @decide_eq_true _ _ h

theorem no_ear : allWords 0=true := by
  refine allWords_of_forall 0 ?_
  intro S hS hsub a t ht T _hT hfit hlinks
  have hcard : S.card = 0 := (Finset.mem_powersetCard.mp hS).2
  have hSe : S = ∅ := Finset.card_eq_zero.mp hcard
  exact checkAllFor_sound (s := []) (by simp [hSe]) fast_no_ear hsub a t ht T hfit hlinks

theorem one_ear : allWords 1=true := by
  refine allWords_of_forall 1 ?_
  intro S hS hsub a t ht T _hT hfit hlinks
  have hcard : S.card = 1 := (Finset.mem_powersetCard.mp hS).2
  obtain ⟨s0, rfl⟩ := Finset.card_eq_one.mp hcard
  have hok := List.all_eq_true.mp fast_one_ear s0 (List.mem_finRange s0)
  exact checkAllFor_sound (s := [s0]) (by simp) hok hsub a t ht T hfit hlinks

theorem two_ear : allWords 2=true := by
  refine allWords_of_forall 2 ?_
  intro S hS hsub a t ht T _hT hfit hlinks
  have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
  obtain ⟨s0, s1, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hok := List.all_eq_true.mp (List.all_eq_true.mp fast_two_ear s0 (List.mem_finRange s0)) s1 (List.mem_finRange s1)
    simp only [hlt, ↓reduceIte] at hok
    exact checkAllFor_sound (s := [s0, s1]) (by simp) hok hsub a t ht T hfit hlinks
  · have hok := List.all_eq_true.mp (List.all_eq_true.mp fast_two_ear s1 (List.mem_finRange s1)) s0 (List.mem_finRange s0)
    simp only [hgt, ↓reduceIte] at hok
    exact checkAllFor_sound (s := [s1, s0]) (by simp [or_comm]) hok hsub a t ht T hfit hlinks

private theorem occurrence_sum (price : Slot→ℝ) (v : List Slot) :
    total price v=∑ j : Slot,(occurrences j v:ℝ)*price j := by
  induction v with
  | nil => simp [total,occurrences]
  | cons i v ih =>
    change price i+total price v=_
    simp only [occurrences,Nat.cast_add,add_mul,Finset.sum_add_distrib,←ih]
    have point (j : Slot) : ((if i=j then 1 else 0:ℕ):ℝ)*price j=if j=i then price i else 0 := by
      by_cases eq : i=j
      · subst j;simp
      · simp [eq,Ne.symm eq]
    simp_rw [point];simp [add_comm]

theorem word_sum {S T : Finset Slot} {a : Slot} {t : Fin 6} (wd : Describes S T a t) (f : Slot→ℝ) :
    total f (leftHalf S T a t)+total f (rightHalf S T a t)=∑ i∈keptStarts S T,f i := by
  let K := keptStarts S T
  let l := leftHalf S T a t
  let r := rightHalf S T a t
  have count := wd.2.2.2.2.2
  have coeff (j : Slot) : (occurrences j l:ℝ)*f j+(occurrences j r:ℝ)*f j=if j∈K then f j else 0 := by
    rw [←add_mul]
    have H := congrArg (fun n : ℕ => (n:ℝ)) (count j)
    by_cases m : j∈K <;> simp [K,m] at H ⊢ <;> rw [H] <;> simp
  rw [occurrence_sum,occurrence_sum,←Finset.sum_add_distrib]
  change (∑ j : Slot,((occurrences j l:ℝ)*f j+(occurrences j r:ℝ)*f j))=∑ j∈K,f j
  simp_rw [coeff]
  rw [←Finset.sum_filter]
  exact congrArg (fun s : Finset Slot => ∑ j∈s,f j) (by ext j; simp)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
theorem actual_word (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) {z : Fin n}
    (zo : z∉positiveOwners d) {a : Slot} {t : Fin 6} (small : t.val≤3) (fit : Fits (ownerSlots D hb z) a t)
    (actual : sideFaces D.labels.1 (positiveOwners d) z=(sides (ownerSlots D hb z)).image (siteFace D hb z))
    (few : (origins D hb).card≤2) : Describes (origins D hb) (ownerSlots D hb z) a t := by
  let S := origins D hb
  let k : Fin 3 := ⟨S.card,Nat.lt_succ_of_le few⟩
  have valid (j : Fin 3) : allWords j=true := by
    have range := j.isLt
    rcases (show j.val=0 ∨ j.val=1 ∨ j.val=2 by omega) with e|e|e
    · exact (Fin.ext e : j=0).symm ▸ no_ear
    · exact (Fin.ext e : j=1).symm ▸ one_ear
    · exact (Fin.ext e : j=2).symm ▸ two_ear
  have ok := valid k
  unfold allWords at ok
  exact (of_decide_eq_true ok) S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩)
    (K11.Classification.SeventeenEleven.Ear.Many.starts_kept D hb) a t small _ (Finset.mem_powerset.mpr fit.2.2.2.1) fit (leaf_indices D hb zo small fit actual)

end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics
