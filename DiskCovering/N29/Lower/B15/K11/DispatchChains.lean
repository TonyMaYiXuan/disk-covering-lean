module

public import DiskCovering.N29.Lower.B15.K11.DispatchLight
public import DiskCovering.N29.Lower.B15.Four.Chains

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
open scoped BigOperators
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes rim cancel integral edgeValue triangle_bill cancel_sum boundary_value polygon)
def toCore (b : Bool) (s : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S) (x : Fin 14) : Fin 14 :=
  if h:x.val<11 then DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite (spin b s ⟨x.val,h⟩) else x
def toRing (b : Bool) (s : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S) (x : Fin 14) : Fin 14 :=
  if h:x.val<11 then let j : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S := ⟨x.val,h⟩;DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite (if b then s-j else j-s) else x
def act (f : Fin 14→Fin 14) (t : Tri) : Tri := (f t.1,f t.2.1,f t.2.2)
def cycle (t : Tri) : Tri := if t.1≤t.2.1 ∧ t.1≤t.2.2 then t else
  if t.2.1≤t.2.2 then (t.2.1,t.2.2,t.1) else (t.2.2,t.1,t.2.1)
def rawTriangle (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) (j : Fin 15) : Tri := unpack (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.token i j)
def surface (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) (b : Bool) (s : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S) := List.ofFn (fun j : Fin 15=>
  let t:=act (toRing b s) (rawTriangle i j)
  let minus:=(orientation.getD i.val 0).toNat.testBit j.val
  cycle (if b != minus then (t.1,t.2.2,t.2.1) else t))
def coreOK (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) := decide (∀ b s,let fs:=surface i b s
  fs.length=15 ∧ fs.Nodup ∧ (∀ t∈fs,(nodes t).image (toCore b s)∈DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.source i) ∧
    cancel (fs.flatMap Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary++rim DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite true) []=[])
def bare (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) := ∀ t∈DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.source i,∃ a∈t,11≤a.val
instance (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) : Decidable (bare i) := by unfold bare;infer_instance
def ear (j : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S) : Tri := (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite j,DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite (j+1),DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite (j+2))
def dead (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id) (fs : List Tri) := ∃ j : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S,DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt i (j+1)=0 ∧ cycle (ear j)∈fs
instance (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id) (fs : List Tri) : Decidable (dead i fs) := by unfold dead;infer_instance
def rename (v : Fin 3) (x : Fin 14) : Fin 14 := if x.val<11 then x else ⟨11+v.val,by omega⟩
def selected (n : Responses.Wallet.Index) (v : Fin 3) := (named n).map (fun t=>cycle (act (rename v) t))
def rest (fs : List Tri) (n : Responses.Wallet.Index) (v : Fin 3) := fs.filter (fun t=>!(selected n v).contains t)
def traced (fs : List Tri) (n : Responses.Wallet.Index) (v : Fin 3) :=
  (rest fs n v).length+(named n).length=15 ∧
    cancel (((rest fs n v++selected n v).flatMap Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary)++rim DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite true) []=[]
instance (fs : List Tri) (n : Responses.Wallet.Index) (v : Fin 3) : Decidable (traced fs n v) := by unfold traced;infer_instance
def fits (id : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id) (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) (fs : List Tri) (n : Responses.Wallet.Index) (v : Fin 3) : Prop :=
  word n=id ∧ kind n<6 ∧ (kind n=5 → bare i) ∧ (selected n v).Nodup ∧ (∀ t∈selected n v,t∈fs) ∧ traced fs n v
attribute [local irreducible] kind selected word in
instance (id : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id) (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) (fs : List Tri) (n : Responses.Wallet.Index) (v : Fin 3) :
    Decidable (fits id i fs n v) := by
  unfold fits
  let _ : Decidable (kind n = 5 → bare i) := inferInstance
  let _ : Decidable (∀ t ∈ selected n v, t ∈ fs) := List.decidableBAll _ _
  infer_instance


/-! ### Fast pure-Lean `coreOK` (`@[csimp]`, O(1) tripleRank + O(n) skew-balance array) -/

section CoreOKFast
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (Edge)
abbrev bdry := DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary (n := 14)

/-! ### 1. Bitmask injectivity for `CoreCensus.mask` -/

private theorem add_eq_or_of_and_zero : ∀ a b : Nat, a &&& b = 0 → a + b = a ||| b := by
  intro a b
  induction hn : a + b using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    intro h
    by_cases ha : a = 0
    · subst ha; subst hn; simp
    by_cases hb : b = 0
    · subst hb; subst hn; simp
    have h0 : (a &&& b).testBit 0 = false := by rw [h]; simp
    rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
    have hdiv : (a / 2) &&& (b / 2) = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.zero_testBit]
      have hk := congrArg (fun x => x.testBit (k + 1)) h
      rw [Nat.testBit_and, Nat.zero_testBit] at hk
      simpa [Nat.testBit_div_two] using hk
    have hih := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl hdiv
    subst hn
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      cases h1 : decide (a % 2 = 1) <;> cases h2 : decide (b % 2 = 1) <;> simp_all <;> omega
    | succ k =>
      have hdiv_eq : (a + b) / 2 = a / 2 + b / 2 := by
        cases h1 : decide (a % 2 = 1) <;> cases h2 : decide (b % 2 = 1) <;> simp_all <;> omega
      rw [Nat.testBit_succ, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, hdiv_eq, hih,
          Nat.testBit_or]

private theorem testBit_sum_two_pow (s : Finset (Fin 14)) :
    ∀ k, (s.sum (fun v => 2 ^ v.val)).testBit k = decide (∃ v ∈ s, v.val = k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k; simp
  | @insert a s ha ih =>
    intro k
    rw [Finset.sum_insert ha]
    have hnot : (s.sum (fun v => 2 ^ v.val)).testBit a.val = false := by
      rw [ih a.val]
      simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro v hv eq
      exact ha (Fin.ext eq ▸ hv)
    have hand : 2 ^ a.val &&& s.sum (fun v => 2 ^ v.val) = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hj : a.val = j
      · subst hj; simp [hnot]
      · simp [hj]
    rw [add_eq_or_of_and_zero _ _ hand, Nat.testBit_or, Nat.testBit_two_pow, ih k]
    by_cases hk : a.val = k
    · subst hk; simp
    · simp [hk]

private theorem mask_inj {f g : CoreCensus.Face} (h : CoreCensus.mask f = CoreCensus.mask g) : f = g := by
  ext v
  have hb := congrArg (fun n => n.testBit v.val) h
  change (f.sum (fun u => 2 ^ u.val)).testBit v.val = (g.sum (fun u => 2 ^ u.val)).testBit v.val at hb
  rw [testBit_sum_two_pow, testBit_sum_two_pow] at hb
  have hiff : (∃ u ∈ f, u.val = v.val) ↔ (∃ u ∈ g, u.val = v.val) := by
    simpa only [decide_eq_decide] using hb
  constructor
  · intro hv; obtain ⟨u, hu, heq⟩ := hiff.mp ⟨v, hv, rfl⟩; exact Fin.ext heq ▸ hu
  · intro hv; obtain ⟨u, hu, heq⟩ := hiff.mpr ⟨v, hv, rfl⟩; exact Fin.ext heq ▸ hu

private theorem mask_lt_16384 (f : CoreCensus.Face) : CoreCensus.mask f < 16384 := by
  change f.sum (fun v => 2 ^ v.val) < 2 ^ 14
  apply Nat.lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.subset_univ f))
  decide

private theorem mask_nodes_eq (t : Tri) (f : Fin 14 → Fin 14) :
    CoreCensus.mask ((nodes t).image f) = (1 <<< (f t.1).val) ||| (1 <<< (f t.2.1).val) ||| (1 <<< (f t.2.2).val) := by
  apply Nat.eq_of_testBit_eq; intro k
  change (((nodes t).image f).sum (fun v => 2 ^ v.val)).testBit k = _
  rw [testBit_sum_two_pow]
  simp only [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
    nodes, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : (f t.1).val = k <;> by_cases h2 : (f t.2.1).val = k <;> by_cases h3 : (f t.2.2).val = k <;>
    simp [h1, h2, h3]

/-! ### 2. O(1) `tripleRank` lookup replacing `CoreCensus.source i` reconstruction -/

def foldRank (l : List (CoreCensus.Face × Nat)) (a : Array Nat) : Array Nat :=
  l.foldl (fun acc q => acc.setIfInBounds (CoreCensus.mask q.1) (364 - q.2)) a

private theorem foldRank_getD (l : List (CoreCensus.Face × Nat)) (a : Array Nat) (m : Nat)
    (hm : m < a.size) (hb : ∀ q ∈ l, CoreCensus.mask q.1 < a.size ∧ q.2 < 364) :
    (∀ q ∈ l, CoreCensus.mask q.1 ≠ m) → (foldRank l a).getD m 0 = a.getD m 0 := by
  induction l generalizing a with
  | nil => intro _; rfl
  | cons q qs ih =>
    intro hne
    have hq := hb q (by simp)
    have hsize : (a.setIfInBounds (CoreCensus.mask q.1) (364 - q.2)).size = a.size := by simp
    have step := ih (a.setIfInBounds (CoreCensus.mask q.1) (364 - q.2)) (by omega)
      (fun x hx => by rw [hsize]; exact hb x (List.mem_cons_of_mem _ hx))
      (fun x hx => hne x (List.mem_cons_of_mem _ hx))
    have hneq : CoreCensus.mask q.1 ≠ m := hne q (by simp)
    rw [foldRank, List.foldl_cons]
    change (foldRank qs (a.setIfInBounds (CoreCensus.mask q.1) (364 - q.2))).getD m 0 = a.getD m 0
    rw [step]
    simp [Array.getD, hneq, hm]

private theorem foldRank_getD_mem (l : List (CoreCensus.Face × Nat)) (a : Array Nat) (q0 : CoreCensus.Face × Nat)
    (hm : q0 ∈ l) (hnd : (l.map (fun q => CoreCensus.mask q.1)).Nodup)
    (hb : ∀ q ∈ l, CoreCensus.mask q.1 < a.size ∧ q.2 < 364) :
    (foldRank l a).getD (CoreCensus.mask q0.1) 0 = 364 - q0.2 := by
  induction l generalizing a with
  | nil => cases hm
  | cons q qs ih =>
    have hq := hb q (by simp)
    have hsize : (a.setIfInBounds (CoreCensus.mask q.1) (364 - q.2)).size = a.size := by simp
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hmem
    · rw [foldRank, List.foldl_cons]
      have hnone : ∀ x ∈ qs, CoreCensus.mask x.1 ≠ CoreCensus.mask q0.1 := by
        intro x hx heq
        exact hnd.1 (List.mem_map.mpr ⟨x, hx, heq⟩)
      change (foldRank qs (a.setIfInBounds (CoreCensus.mask q0.1) (364 - q0.2))).getD (CoreCensus.mask q0.1) 0 = _
      rw [foldRank_getD qs _ _ (by omega)
        (fun x hx => by rw [hsize]; exact hb x (List.mem_cons_of_mem _ hx)) hnone]
      simp [Array.getD, hq.1]
    · rw [foldRank, List.foldl_cons]
      exact ih _ hmem hnd.2 (fun x hx => by rw [hsize]; exact hb x (List.mem_cons_of_mem _ hx))

def tripleRank : Array Nat :=
  foldRank CoreCensus.Catalog.triples.zipIdx (Array.replicate 16384 0)

private theorem triples_ok :
    CoreCensus.Catalog.triples.length = 364 ∧
    (CoreCensus.Catalog.triples.map CoreCensus.mask).Nodup := by
  decide +kernel

private theorem map_fst_zipIdx_aux {α} : ∀ (l : List α) (k : Nat), (l.zipIdx k).map Prod.fst = l
  | [], _ => rfl
  | _ :: xs, k => congrArg (_ :: ·) (map_fst_zipIdx_aux xs (k + 1))

private theorem mem_zipIdx_aux {α} : ∀ (l : List α) (k : Nat) (x : α) (j : Nat),
    (x, j) ∈ l.zipIdx k ↔ k ≤ j ∧ l[j - k]? = some x
  | [], _, _, _ => by simp
  | a :: xs, k, x, j => by
    rw [List.zipIdx_cons, List.mem_cons, mem_zipIdx_aux xs (k + 1) x j]
    by_cases hj : j = k
    · subst hj; simp [eq_comm]
    · constructor
      · rintro (heq | ⟨hle, hget⟩)
        · cases heq; exact absurd rfl hj
        · have hsub : j - k = (j - (k + 1)) + 1 := by omega
          exact ⟨by omega, by simpa [hsub] using hget⟩
      · rintro ⟨hle, hget⟩
        right
        have hsub : j - k = (j - (k + 1)) + 1 := by omega
        exact ⟨by omega, by simpa [hsub] using hget⟩

private theorem inSourceFast_eq (code : Nat) (f : CoreCensus.Face) :
    let r := tripleRank.getD (CoreCensus.mask f) 0
    ((0 < r) && code.testBit (r - 1)) =
      decide (f ∈ ((CoreCensus.Catalog.triples.zipIdx.filter (fun q => code.testBit (363 - q.2))).map Prod.fst).toFinset) := by
  have hlen := triples_ok.1
  have hndMap : (CoreCensus.Catalog.triples.zipIdx.map (fun q => CoreCensus.mask q.1)).Nodup := by
    have : CoreCensus.Catalog.triples.zipIdx.map (fun q => CoreCensus.mask q.1) =
        CoreCensus.Catalog.triples.map CoreCensus.mask := by
      change CoreCensus.Catalog.triples.zipIdx.map (CoreCensus.mask ∘ Prod.fst) = _
      rw [← List.map_map, map_fst_zipIdx_aux]
    rw [this]; exact triples_ok.2
  have hb : ∀ q ∈ CoreCensus.Catalog.triples.zipIdx, CoreCensus.mask q.1 < (Array.replicate 16384 0).size ∧ q.2 < 364 := by
    intro q hq
    rw [Array.size_replicate]
    refine ⟨mask_lt_16384 q.1, ?_⟩
    obtain ⟨_, hget⟩ := (mem_zipIdx_aux CoreCensus.Catalog.triples 0 q.1 q.2).mp hq
    simp only [Nat.sub_zero] at hget
    have hlt : q.2 < CoreCensus.Catalog.triples.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hget
      cases hget
    omega
  by_cases hmem : f ∈ CoreCensus.Catalog.triples
  · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
    have hqmem : (f, k) ∈ CoreCensus.Catalog.triples.zipIdx := by
      rw [mem_zipIdx_aux]
      exact ⟨Nat.zero_le k, by simp [List.getElem?_eq_getElem hk, hget]⟩
    have hval : tripleRank.getD (CoreCensus.mask f) 0 = 364 - k :=
      foldRank_getD_mem _ _ (f, k) hqmem hndMap hb
    have hpos : 0 < 364 - k := by omega
    have hsub : 364 - k - 1 = 363 - k := by omega
    have hrhs : f ∈ ((CoreCensus.Catalog.triples.zipIdx.filter (fun q => code.testBit (363 - q.2))).map Prod.fst).toFinset ↔
        code.testBit (363 - k) = true := by
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Prod.exists]
      constructor
      · rintro ⟨a, j, ⟨haj, hbit⟩, hfa⟩
        subst hfa
        have hjeq : j = k := by
          obtain ⟨_, hgetJ⟩ := (mem_zipIdx_aux CoreCensus.Catalog.triples 0 a j).mp haj
          simp only [Nat.sub_zero] at hgetJ
          have hjlt : j < CoreCensus.Catalog.triples.length := by
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at hgetJ
            cases hgetJ
          have ha : CoreCensus.Catalog.triples[j]'hjlt = a := by
            rw [List.getElem?_eq_getElem hjlt] at hgetJ
            exact Option.some.inj hgetJ
          have hndT : CoreCensus.Catalog.triples.Nodup := List.Nodup.of_map CoreCensus.mask triples_ok.2
          exact (List.Nodup.getElem_inj_iff hndT).mp (ha.trans hget.symm)
        subst hjeq; exact hbit
      · intro hbit
        exact ⟨f, k, ⟨hqmem, hbit⟩, rfl⟩
    dsimp only
    rw [hval, hsub]
    simp [hpos, hrhs]
  · have hnone : ∀ q ∈ CoreCensus.Catalog.triples.zipIdx, CoreCensus.mask q.1 ≠ CoreCensus.mask f := by
      intro q hq heq
      have hqf : q.1 = f := mask_inj heq
      obtain ⟨_, hgetQ⟩ := (mem_zipIdx_aux CoreCensus.Catalog.triples 0 q.1 q.2).mp hq
      simp only [Nat.sub_zero] at hgetQ
      have hk : q.2 < CoreCensus.Catalog.triples.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hgetQ
        cases hgetQ
      have hqget : CoreCensus.Catalog.triples[q.2]'hk = q.1 := by
        rw [List.getElem?_eq_getElem hk] at hgetQ
        exact Option.some.inj hgetQ
      exact hmem (hqf ▸ hqget ▸ List.getElem_mem hk)
    have hval : tripleRank.getD (CoreCensus.mask f) 0 = 0 := by
      rw [tripleRank, foldRank_getD _ _ _ (by rw [Array.size_replicate]; exact mask_lt_16384 f) hb hnone]
      simp [Array.getD, mask_lt_16384 f]
    have hnot : f ∉ ((CoreCensus.Catalog.triples.zipIdx.filter (fun q => code.testBit (363 - q.2))).map Prod.fst).toFinset := by
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, not_exists, not_and, and_imp]
      intro q hq _ heq
      exact hnone q hq (congrArg CoreCensus.mask heq)
    dsimp only
    rw [hval]
    simp [hnot]

/-! ### 3. O(n) `cancel` equivalence via `Array Int` skew-balance -/

private theorem count_erase_le_nat {α} [BEq α] [LawfulBEq α] (a b : α) (l : List α) :
    (l.erase a).count b ≤ l.count b := by
  by_cases h : b = a
  · subst h; rw [List.count_erase_self]; omega
  · rw [List.count_erase_of_ne h]

private def net (l : List (Edge 14)) (e : Edge 14) : Int :=
  if e.1 = e.2 then ((l.count e % 2 : Nat) : Int)
  else (l.count e : Int) - (l.count e.swap : Int)

private def Clean (st : List (Edge 14)) : Prop :=
  (∀ e : Edge 14, e.1 ≠ e.2 → st.count e = 0 ∨ st.count e.swap = 0) ∧
  (∀ e : Edge 14, e.1 = e.2 → st.count e ≤ 1)

private theorem net_step (a : Edge 14) (st : List (Edge 14)) (hC : Clean st) :
    let st' := if a.swap ∈ st then st.erase a.swap else a :: st
    Clean st' ∧ ∀ e : Edge 14, net st' e = net (a :: st) e := by
  dsimp only
  by_cases hm : a.swap ∈ st
  · rw [ite_eq_left hm]
    constructor
    · refine ⟨fun e hne => ?_, fun e heq => ?_⟩
      · rcases hC.1 e hne with h1 | h2
        · left; exact Nat.eq_zero_of_le_zero ((count_erase_le_nat a.swap e st).trans_eq h1)
        · right; exact Nat.eq_zero_of_le_zero ((count_erase_le_nat a.swap e.swap st).trans_eq h2)
      · exact (count_erase_le_nat a.swap e st).trans (hC.2 e heq)
    · intro e
      unfold net
      have hpos : 0 < st.count a.swap := List.count_pos_iff.mpr hm
      by_cases heq : e.1 = e.2
      · simp only [ite_eq_left heq]
        by_cases hea : e = a
        · subst hea
          have hsw : e.swap = e := Prod.ext heq.symm heq
          rw [hsw] at hm hpos ⊢
          have hle := hC.2 e heq
          have h1 : st.count e = 1 := by omega
          rw [List.count_erase_self, List.count_cons_self, h1]
        · have hne_sw : e ≠ a.swap := by
            intro hs
            rcases e with ⟨e1, e2⟩; rcases a with ⟨a1, a2⟩
            simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq hs
            exact hea (Prod.ext (hs.1.trans (by rw [← hs.2, ← heq, hs.1])) (hs.2.trans (by rw [← hs.1, heq, hs.2])))
          rw [List.count_erase_of_ne hne_sw, List.count_cons_of_ne (Ne.symm hea)]
      · simp only [ite_eq_right heq]
        by_cases h1 : e = a
        · subst h1
          have hne_sw : e ≠ e.swap := fun h => heq (congrArg Prod.fst h)
          have h0 : st.count e = 0 := by
            rcases hC.1 e heq with hz | hz
            · exact hz
            · omega
          rw [List.count_erase_of_ne hne_sw, List.count_erase_self, List.count_cons_self,
              List.count_cons_of_ne hne_sw, h0]
          omega
        · by_cases h2 : e = a.swap
          · subst h2
            have hsw : a.swap.swap = a := Prod.ext rfl rfl
            have hne_sw : a ≠ a.swap := fun h => heq (by
              have h1 : a.1 = a.2 := congrArg Prod.fst h
              change a.2 = a.1
              exact h1.symm)
            have h0 : st.count a = 0 := by
              rcases hC.1 a (fun h => heq h.symm) with hz | hz
              · exact hz
              · omega
            rw [hsw, List.count_erase_self, List.count_erase_of_ne hne_sw,
                List.count_cons_of_ne hne_sw, List.count_cons_self, h0]
            omega
          · have hne1 : e ≠ a.swap := h2
            have hne2 : e.swap ≠ a.swap := fun h => h1 (by simpa using congrArg Prod.swap h)
            have hne3 : a ≠ e.swap := fun h => h2 (by simpa using congrArg Prod.swap h.symm)
            rw [List.count_erase_of_ne hne1, List.count_erase_of_ne hne2,
                List.count_cons_of_ne (Ne.symm h1), List.count_cons_of_ne hne3]
  · rw [ite_eq_right hm]
    constructor
    · refine ⟨fun e hne => ?_, fun e heq => ?_⟩
      · by_cases h1 : e = a
        · subst h1
          right; rw [List.count_cons_of_ne (fun h => hne (congrArg Prod.fst h))]
          exact List.count_eq_zero.mpr hm
        · by_cases h2 : e.swap = a
          · left; rw [List.count_cons_of_ne (Ne.symm h1)]
            have : e = a.swap := by simpa using congrArg Prod.swap h2
            rw [this]; exact List.count_eq_zero.mpr hm
          · rw [List.count_cons_of_ne (Ne.symm h1), List.count_cons_of_ne (Ne.symm h2)]
            exact hC.1 e hne
      · by_cases h1 : e = a
        · subst h1
          have hsw : e.swap = e := Prod.ext heq.symm heq
          rw [hsw] at hm
          rw [List.count_cons_self, List.count_eq_zero.mpr hm]
        · rw [List.count_cons_of_ne (Ne.symm h1)]; exact hC.2 e heq
    · intro _; rfl

private theorem cancel_spec (l st : List (Edge 14)) (hC : Clean st) :
    Clean (cancel l st) ∧ ∀ e : Edge 14, net (cancel l st) e = net (l ++ st) e := by
  induction l generalizing st with
  | nil => exact ⟨hC, fun _ => rfl⟩
  | cons a l ih =>
    have hs := net_step a st hC
    obtain ⟨hC', hnet⟩ := ih (if a.swap ∈ st then st.erase a.swap else a :: st) hs.1
    refine ⟨hC', fun e => ?_⟩
    rw [cancel, hnet e]
    have hcnt (x : Edge 14) :
        (l ++ if a.swap ∈ st then st.erase a.swap else a :: st).count x =
          l.count x + (if a.swap ∈ st then st.erase a.swap else a :: st).count x :=
      List.count_append
    have hcnt2 (x : Edge 14) : ((a :: l) ++ st).count x = l.count x + (a :: st).count x := by
      simp [List.count_append, List.count_cons]; omega
    have hs_e := hs.2 e
    unfold net at hs_e ⊢
    rw [hcnt, hcnt, hcnt2, hcnt2]
    by_cases heq : e.1 = e.2
    · simp only [ite_eq_left heq] at hs_e ⊢
      omega
    · simp only [ite_eq_right heq] at hs_e ⊢
      omega

private theorem cancel_nil_iff (l : List (Edge 14)) :
    cancel l [] = [] ↔ ∀ e : Edge 14, net l e = 0 := by
  have hC0 : Clean ([] : List (Edge 14)) := ⟨fun _ _ => Or.inl rfl, fun _ _ => Nat.zero_le _⟩
  obtain ⟨hC, hnet⟩ := cancel_spec l [] hC0
  constructor
  · intro h e
    have := hnet e
    rw [h, List.append_nil] at this
    rw [← this]
    simp [net]
  · intro hzero
    cases hs : cancel l [] with
    | nil => rfl
    | cons e es =>
      have hn : net (cancel l []) e = 0 := by
        rw [hnet e, List.append_nil]; exact hzero e
      rw [hs] at hn hC
      have hpos : 0 < (e :: es).count e := by simp
      unfold net at hn
      by_cases heq : e.1 = e.2
      · simp only [ite_eq_left heq] at hn
        have hle := hC.2 e heq
        omega
      · simp only [ite_eq_right heq] at hn
        rcases hC.1 e heq with h1 | h2
        · omega
        · omega

/-! ### 4. Array Int balance checker -/

def idx14 (u v : Nat) : Nat := 14 * u + v

def addEdge (arr : Array Int) (u v : Nat) : Array Int :=
  if u == v then
    let idx := idx14 u u
    arr.setIfInBounds idx (1 - arr.getD idx 0)
  else
    let i1 := idx14 u v
    let i2 := idx14 v u
    (arr.setIfInBounds i1 (arr.getD i1 0 + 1)).setIfInBounds i2 (arr.getD i2 0 - 1)

private theorem idx14_inj {u1 v1 u2 v2 : Nat} (_hu1 : u1 < 14) (hv1 : v1 < 14)
    (_hu2 : u2 < 14) (hv2 : v2 < 14) (h : idx14 u1 v1 = idx14 u2 v2) : u1 = u2 ∧ v1 = v2 := by
  dsimp [idx14] at h; omega

private theorem addEdge_size (arr : Array Int) (u v : Nat) : (addEdge arr u v).size = arr.size := by
  unfold addEdge; split <;> simp

private theorem getD_setIfInBounds_self (a : Array Int) (i : Nat) (x : Int) (hi : i < a.size) :
    (a.setIfInBounds i x).getD i 0 = x := by
  simp [Array.getD, hi]

private theorem getD_setIfInBounds_ne (a : Array Int) (i j : Nat) (x : Int) (hne : i ≠ j) :
    (a.setIfInBounds i x).getD j 0 = a.getD j 0 := by
  simp only [Array.getD, Array.size_setIfInBounds]
  by_cases hj : j < a.size
  · simp [hj, Array.getElem_setIfInBounds_ne hj hne]
  · simp [hj]

private theorem foldEdges_spec (l : List (Edge 14)) (init : List (Edge 14)) (arr : Array Int)
    (hsize : arr.size = 196)
    (hinv : ∀ e : Edge 14, arr.getD (idx14 e.1.val e.2.val) 0 = net init e) :
    let res := l.foldl (fun a e => addEdge a e.1.val e.2.val) arr
    res.size = 196 ∧ ∀ e : Edge 14, res.getD (idx14 e.1.val e.2.val) 0 = net (l.reverse ++ init) e := by
  induction l generalizing init arr with
  | nil => exact ⟨hsize, hinv⟩
  | cons a l ih =>
    let arr' := addEdge arr a.1.val a.2.val
    have hs' : arr'.size = 196 := (addEdge_size arr a.1.val a.2.val).trans hsize
    have hi' : ∀ e : Edge 14, arr'.getD (idx14 e.1.val e.2.val) 0 = net (a :: init) e := by
      intro e
      have he1 := e.1.isLt; have he2 := e.2.isLt
      have ha1 := a.1.isLt; have ha2 := a.2.isLt
      have hidx_a : idx14 a.1.val a.2.val < arr.size := by dsimp [idx14]; omega
      have hidx_as : idx14 a.2.val a.1.val < arr.size := by dsimp [idx14]; omega
      dsimp only [arr', addEdge]
      by_cases hab : a.1.val == a.2.val
      · rw [ite_eq_left hab]
        have haeq : a.1 = a.2 := Fin.ext (beq_iff_eq.mp hab)
        by_cases hsame : e = a
        · subst hsame
          have hself : idx14 e.1.val e.1.val = idx14 e.1.val e.2.val := by rw [haeq]
          rw [hself, getD_setIfInBounds_self _ _ _ hidx_a, hinv e]
          unfold net; simp only [ite_eq_left haeq, List.count_cons_self]; omega
        · have hne_i : idx14 a.1.val a.1.val ≠ idx14 e.1.val e.2.val := fun h =>
            let ⟨h1, h2⟩ := idx14_inj ha1 ha1 he1 he2 h
            hsame (Prod.ext (Fin.ext h1.symm) (Fin.ext (h2.symm.trans (congrArg Fin.val haeq))))
          rw [getD_setIfInBounds_ne _ _ _ _ hne_i, hinv e]
          unfold net
          have hne_sw : e.swap ≠ a := by
            intro hs; apply hsame
            rcases e with ⟨e1, e2⟩; rcases a with ⟨a1, a2⟩
            simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hs haeq
            exact Prod.ext (hs.2.trans haeq.symm) (hs.1.trans haeq)
          by_cases heeq : e.1 = e.2
          · simp [heeq, List.count_cons_of_ne (Ne.symm hsame)]
          · simp [heeq, List.count_cons_of_ne (Ne.symm hsame), List.count_cons_of_ne (Ne.symm hne_sw)]
      · rw [ite_eq_right hab]
        have hane : a.1 ≠ a.2 := fun h => hab (beq_iff_eq.mpr (congrArg Fin.val h))
        have hne_12 : idx14 a.1.val a.2.val ≠ idx14 a.2.val a.1.val := fun h =>
          hane (Fin.ext (idx14_inj ha1 ha2 ha2 ha1 h).1)
        by_cases h1 : e = a
        · subst h1
          rw [getD_setIfInBounds_ne _ _ _ _ hne_12.symm, getD_setIfInBounds_self _ _ _ hidx_a, hinv e]
          unfold net
          have hne_sw : e ≠ e.swap := fun h => hane (congrArg Prod.fst h)
          simp [hane, List.count_cons_self, List.count_cons_of_ne hne_sw]; omega
        · by_cases h2 : e = a.swap
          · subst h2
            change ((arr.setIfInBounds (idx14 a.1.val a.2.val) (arr.getD (idx14 a.1.val a.2.val) 0 + 1)).setIfInBounds
              (idx14 a.2.val a.1.val) (arr.getD (idx14 a.2.val a.1.val) 0 - 1)).getD (idx14 a.2.val a.1.val) 0 = _
            rw [getD_setIfInBounds_self _ _ _ (by simp [hidx_as])]
            have hinv_s : arr.getD (idx14 a.2.val a.1.val) 0 = net init a.swap := hinv a.swap
            rw [hinv_s]
            unfold net
            have hne_sw : a ≠ a.swap := fun h => hane (congrArg Prod.fst h)
            have hsw : a.swap.swap = a := Prod.ext rfl rfl
            simp [hane.symm, hsw, List.count_cons_self, List.count_cons_of_ne hne_sw]; omega
          · have hi1 : idx14 a.1.val a.2.val ≠ idx14 e.1.val e.2.val := fun h =>
              let ⟨u, v⟩ := idx14_inj ha1 ha2 he1 he2 h
              h1 (Prod.ext (Fin.ext u.symm) (Fin.ext v.symm))
            have hi2 : idx14 a.2.val a.1.val ≠ idx14 e.1.val e.2.val := fun h =>
              let ⟨u, v⟩ := idx14_inj ha2 ha1 he1 he2 h
              h2 (Prod.ext (Fin.ext u.symm) (Fin.ext v.symm))
            rw [getD_setIfInBounds_ne _ _ _ _ hi2, getD_setIfInBounds_ne _ _ _ _ hi1, hinv e]
            unfold net
            have hsw_ne : a ≠ e.swap := fun h => h2 (by simpa using congrArg Prod.swap h.symm)
            by_cases heeq : e.1 = e.2
            · simp [heeq, List.count_cons_of_ne (Ne.symm h1)]
            · simp [heeq, List.count_cons_of_ne (Ne.symm h1), List.count_cons_of_ne hsw_ne]
    rw [List.foldl_cons]
    obtain ⟨hs'', hi''⟩ := ih (a :: init) arr' hs' hi'
    refine ⟨hs'', fun e => ?_⟩
    rw [hi'' e]
    unfold net
    have hcnt (x : Edge 14) : (l.reverse ++ a :: init).count x = ((a :: l).reverse ++ init).count x := by
      simp [List.count_append, List.count_cons, List.reverse_cons]
    rw [hcnt e, hcnt e.swap]

private theorem net_perm {l1 l2 : List (Edge 14)} (hp : l1.Perm l2) (e : Edge 14) :
    net l1 e = net l2 e := by
  unfold net
  rw [hp.count_eq e, hp.count_eq e.swap]

private theorem fold_allZero_iff (l : List (Edge 14)) :
    (l.foldl (fun a e => addEdge a e.1.val e.2.val) (Array.replicate 196 0)).all (· == 0) =
      decide (cancel l [] = []) := by
  have hinv0 : ∀ e : Edge 14, (Array.replicate 196 (0 : Int)).getD (idx14 e.1.val e.2.val) 0 = net [] e := by
    intro e
    have : idx14 e.1.val e.2.val < 196 := by dsimp [idx14]; have := e.1.isLt; have := e.2.isLt; omega
    simp [Array.getD, this, net]
  obtain ⟨hsize, hspec⟩ := foldEdges_spec l [] (Array.replicate 196 0) (by simp) hinv0
  apply Bool.eq_iff_iff.mpr
  simp only [Array.all_eq_true, beq_iff_eq, decide_eq_true_eq, cancel_nil_iff]
  constructor
  · intro hall e
    have hlt : idx14 e.1.val e.2.val < 196 := by dsimp [idx14]; have := e.1.isLt; have := e.2.isLt; omega
    have hz := hall (idx14 e.1.val e.2.val) (by omega)
    have hsp := hspec e
    rw [List.append_nil] at hsp
    have hgd : (l.foldl (fun a e => addEdge a e.1.val e.2.val) (Array.replicate 196 0)).getD (idx14 e.1.val e.2.val) 0 = 0 := by
      have hb : idx14 e.1.val e.2.val < (l.foldl (fun a e => addEdge a e.1.val e.2.val) (Array.replicate 196 0)).size := by omega
      simp [Array.getD, hb, hz]
    rw [hgd] at hsp
    have hp := net_perm (List.reverse_perm l) e
    exact hp.symm.trans hsp.symm
  · intro hzero idx hidx
    have hidx' : idx < 196 := by omega
    let e : Edge 14 := (⟨idx / 14, by omega⟩, ⟨idx % 14, by omega⟩)
    have heq : idx14 e.1.val e.2.val = idx := by dsimp [idx14, e]; omega
    have hsp := hspec e
    rw [List.append_nil, heq] at hsp
    have hp := net_perm (List.reverse_perm l) e
    have hz : (l.foldl (fun a e => addEdge a e.1.val e.2.val) (Array.replicate 196 0)).getD idx 0 = 0 :=
      hsp.trans (hp.trans (hzero e))
    simpa [Array.getD, hidx] using hz

/-! ### 5. Fast `nodup` + `coreOKFast` -/

def packTri (t : Tri) : Nat :=
  t.1.val * 256 + t.2.1.val * 16 + t.2.2.val

private theorem packTri_inj {t1 t2 : Tri} (h : packTri t1 = packTri t2) : t1 = t2 := by
  rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
  simp only [packTri] at h
  have ha1 := a1.isLt; have ha2 := a2.isLt
  have hb1 := b1.isLt; have hb2 := b2.isLt
  have hc1 := c1.isLt; have hc2 := c2.isLt
  have ha : a1.val = a2.val := by omega
  have hb : b1.val = b2.val := by omega
  have hc : c1.val = c2.val := by omega
  exact Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) (Fin.ext hc))

def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && nodupNat xs

def nodupFast (l : List Tri) : Bool :=
  nodupNat (l.map packTri)

private theorem nodupNat_eq : ∀ l : List Nat, nodupNat l = decide l.Nodup
  | [] => by simp [nodupNat]
  | x :: xs => by
    simp only [nodupNat, nodupNat_eq xs, List.nodup_cons]
    cases hx : xs.any (· == x)
    · have hnot : x ∉ xs := by
        intro hm
        have htrue : xs.any (· == x) = true := List.any_eq_true.mpr ⟨x, hm, beq_self_eq_true x⟩
        simp [hx] at htrue
      simp [hnot]
    · obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp hx
      have hxy : y = x := beq_iff_eq.mp heq
      subst hxy
      simp [hy]

private theorem nodupFast_eq (l : List Tri) : nodupFast l = decide l.Nodup := by
  unfold nodupFast
  rw [nodupNat_eq]
  apply decide_eq_decide.mpr
  exact (List.nodup_map_iff (fun _ _ => packTri_inj))

def checkOneFast (code : Nat) (i : CoreCensus.Id) (b : Bool) (s : Rings.S) : Bool :=
  let fs := surface i b s
  (fs.length == 15) && nodupFast fs &&
  fs.all (fun t =>
    let r := tripleRank.getD ((1 <<< (toCore b s t.1).val) ||| (1 <<< (toCore b s t.2.1).val) ||| (1 <<< (toCore b s t.2.2).val)) 0
    (0 < r) && code.testBit (r - 1)) &&
  ((fs.flatMap bdry ++ rim CoreCensus.shellSite true).foldl
    (fun a e => addEdge a e.1.val e.2.val) (Array.replicate 196 0)).all (· == 0)

def coreOKFast (i : CoreCensus.Id) : Bool :=
  let code := (CoreCensus.codes[i.val]?.getD 0).toNat
  (List.finRange 11).all (fun s => checkOneFast code i false s && checkOneFast code i true s)

theorem coreOKFast_eq : coreOKFast = coreOK := by
  funext i
  unfold coreOKFast coreOK
  have hcheck (b : Bool) (s : Rings.S) :
      checkOneFast (CoreCensus.codes[i.val]?.getD 0).toNat i b s =
        decide ((surface i b s).length = 15 ∧ (surface i b s).Nodup ∧
          (∀ t ∈ surface i b s, (nodes t).image (toCore b s) ∈ CoreCensus.source i) ∧
          cancel ((surface i b s).flatMap bdry ++ rim CoreCensus.shellSite true) [] = []) := by
    unfold checkOneFast
    dsimp only
    rw [nodupFast_eq, fold_allZero_iff]
    have hmem : ∀ t ∈ surface i b s,
        ((0 < tripleRank.getD ((1 <<< (toCore b s t.1).val) ||| (1 <<< (toCore b s t.2.1).val) ||| (1 <<< (toCore b s t.2.2).val)) 0) &&
          (CoreCensus.codes[i.val]?.getD 0).toNat.testBit (tripleRank.getD ((1 <<< (toCore b s t.1).val) ||| (1 <<< (toCore b s t.2.1).val) ||| (1 <<< (toCore b s t.2.2).val)) 0 - 1)) =
        decide ((nodes t).image (toCore b s) ∈ CoreCensus.source i) := by
      intro t _
      rw [← mask_nodes_eq t (toCore b s)]
      exact inSourceFast_eq _ _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨h1, h2, fun t ht => ?_, h4⟩
      have := Bool.and_eq_true_iff.mpr ⟨decide_eq_true (h3 t ht).1, (h3 t ht).2⟩
      rw [hmem t ht] at this
      exact of_decide_eq_true this
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨h1, h2⟩, fun t ht => ?_⟩, h4⟩
      have := decide_eq_true (h3 t ht)
      rw [← hmem t ht] at this
      exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp this).1, (Bool.and_eq_true_iff.mp this).2⟩
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_finRange, true_implies]
  constructor
  · intro h b s
    cases b
    · exact of_decide_eq_true (hcheck false s ▸ (h s).1)
    · exact of_decide_eq_true (hcheck true s ▸ (h s).2)
  · intro h s
    exact ⟨hcheck false s ▸ decide_eq_true (h false s), hcheck true s ▸ decide_eq_true (h true s)⟩

@[csimp] theorem coreOK_eq_fast : coreOK = coreOKFast := coreOKFast_eq.symm
end CoreOKFast

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
