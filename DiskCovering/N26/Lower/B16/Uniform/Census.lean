module

public import DiskCovering.N26.Lower.B16.Uniform.Routes
public import DiskCovering.Exact.Certificate.FiniteBitset
public import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.N26.Lower.NativeKernel
meta import DiskCovering.N26.Lower.B16.Uniform.Routes
meta import DiskCovering.Exact.Certificate.FiniteBitset
meta import DiskCovering.N26.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform.Census
open DiskCovering.Geometry.Basic (length)

abbrev Label := Fin 10
abbrev Edge := Fin 45
abbrev Face := Fin 120

def subs (k : Nat) : List (Finset Label) :=
  if k=2 then (List.finRange 10).flatMap fun i => (List.finRange 10).filterMap fun j =>
    if i<j then some {i,j} else none
  else (List.finRange 10).flatMap fun i => (List.finRange 10).flatMap fun j =>
    (List.finRange 10).filterMap fun k => if i<j ∧ j<k then some {i,j,k} else none

def pairVec : Vector (Finset Label) 45 := Vector.ofFn fun i => (subs 2).getD i.val ∅
def tripleVec : Vector (Finset Label) 120 := Vector.ofFn fun i => (subs 3).getD i.val ∅
def pair (e : Edge) := pairVec.get e
def triple (f : Face) := tripleVec.get f

def rimList : List (Finset Label) := List.ofFn fun i : Fin 8 =>
  ({⟨i.val,by omega⟩,⟨(finRotate 8 i).val,by omega⟩} : Finset Label)

def rim (e : Edge) : Bool := decide (pair e ∈ rimList)
def capacity (e : Edge) := if rim e then 1 else 2

def edgesVec : Vector (List Edge) 120 := Vector.ofFn fun f => (List.finRange 45).filter (fun e => decide (pair e ⊆ triple f))
def facesVec : Vector (List Face) 45 := Vector.ofFn fun e => (List.finRange 120).filter (fun f => decide (pair e ⊆ triple f))
def edges (f : Face) := edgesVec.get f
def faces (e : Edge) := facesVec.get e

set_option maxRecDepth 10000 in
theorem finiteShape :
    (∀ f : Face, (edges f).toFinset.card=3 ∧ (triple f).card=3) ∧
    (∀ (e : Edge) (f : Face), (e∈edges f ↔ pair e⊆triple f) ∧ (f∈faces e ↔ e∈edges f)) ∧
    Function.Injective pair ∧ Function.Injective triple ∧
    (∀ s : Finset Label, s.card=2 → ∃ e, pair e=s) ∧
    (∀ s : Finset Label, s.card=3 → ∃ f, triple f=s) := by native_decide

def incident (s : Finset Face) (e : Edge) := s.filter (fun f => e∈edges f)
def count (s : Finset Face) (e : Edge) := (incident s e).card
def counts (s : Finset Face) := Vector.ofFn (count s)

def goodCount (s : Finset Face) (e : Edge) : Prop :=
  if rim e then count s e=1 else count s e=0 ∨ count s e=2

def degree (s : Finset Face) (v : Label) : Nat :=
  ((List.finRange 45).filter fun e => decide (v∈pair e ∧ 0<count s e)).length

structure Shape (s : Finset Face) : Prop where
  size : s.card=10
  incidence : ∀ e, goodCount s e
  triangles : ∀ f, (∀ e∈edges f, 0<count s e) → f∈s
  left : 4≤degree s 8
  right : 4≤degree s 9

def closed (s : Finset Face) : Bool :=
  let c := counts s
  (List.finRange 45).all (fun e => if rim e then c.get e==1 else c.get e==0 || c.get e==2) &&
     ((List.finRange 120).all (fun f => !((edges f).all (fun e => 0<c.get e)) || decide (f∈s)) &&
       decide (4≤degree s 8 ∧ 4≤degree s 9))

theorem Shape.closed {s : Finset Face} (h : Shape s) : closed s=true := by
  unfold Census.closed
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun e _ => ?_),
    Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun f _ => ?_),
      decide_eq_true ⟨h.left,h.right⟩⟩⟩
  · have ce := h.incidence e
    cases hb : rim e <;> simpa [hb,goodCount,counts,DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn] using ce
  · apply Bool.or_eq_true_iff.mpr
    by_cases hf : f∈s
    · exact Or.inr (decide_eq_true hf)
    · left
      cases checked : (edges f).all (fun e => 0 < (counts s).get e)
      · rfl
      · exact False.elim (hf (h.triangles f (fun e he => by
          simpa only [counts,DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn,decide_eq_true_eq] using
            List.all_eq_true.mp checked e he)))

structure Action where
  shift : Fin 8
  reverse : Bool
  swap : Bool
  deriving DecidableEq

def actions : List Action := (List.finRange 8).flatMap fun i =>
  [⟨i,false,false⟩,⟨i,true,false⟩,⟨i,false,true⟩,⟨i,true,true⟩]

def perm (g : Action) (v : Label) : Label :=
  if hv : v.val<8 then
    ⟨(if g.reverse then g.shift.val+8-v.val else g.shift.val+v.val)%8,(Nat.mod_lt _ (by decide)).trans (by decide)⟩
  else if g.swap then ⟨17-v.val,by have := v.isLt; omega⟩ else v

def moved (g : Action) (f : Face) : Finset Label := (triple f).image (perm g)
def bitFor (g : Action) (f : Face) : Nat :=
  2^((subs 3).idxOf (moved g f))

def actionAt (i : Fin 32) : Action := ⟨⟨i.val/4,by omega⟩,i.val.testBit 1,i.val.testBit 0⟩
def number (g : Action) : Fin 32 :=
  ⟨4*g.shift.val+(if g.reverse then 2 else 0)+(if g.swap then 1 else 0),by
    have := g.shift.isLt; split_ifs <;> omega⟩
def maskTables := DiskCovering.Exact.Certificate.FiniteTable.materialize (fun g : Fin 32 => bitFor (actionAt g))
def lookup (g : Action) := maskTables.rows.get (number g)
def encoded (g : Action) (s : Finset Face) : Nat :=
  DiskCovering.Exact.Certificate.FiniteBitset.foldUnion s (fun f => (lookup g).get f)

def listed (s : Finset Face) : Bool := actions.any (fun g => !g.reverse && decide (encoded g s∈coreOptions))

theorem at_moved (g : Action) (f j : Face) :
    ((lookup g).get f).testBit j.val=true ↔ triple j=moved g f := by
  have h : ∀ k : Fin 8, ∀ b c : Bool, ∀ f j : Face,
      ((lookup ⟨k,b,c⟩).get f).testBit j.val=true ↔ triple j=moved ⟨k,b,c⟩ f := by native_decide
  exact h _ _ _ _ _

theorem moved_faces (g : Action) (s : Finset Face) (j : Face) :
    (encoded g s).testBit j.val=true ↔ ∃ f∈s, triple j=moved g f := by
  rw [encoded,DiskCovering.Exact.Certificate.FiniteBitset.foldUnion,DiskCovering.Exact.Certificate.FiniteBitset.testBit_fold_lor]
  simp_rw [at_moved]

namespace Search

def Good (r : Edge → Bool) (s : Finset Face) (e : Edge) :=
  if r e then count s e=1 else count s e=0 ∨ count s e=2

def capAt (r : Edge → Bool) (e : Edge) := if r e then 1 else 2

def need (r : Edge → Bool) (c : Vector Nat 45) (e : Edge) : Bool :=
  if r e then c.get e==0 else c.get e==1

def fits (r : Edge → Bool) (s : Finset Face) (c : Vector Nat 45) (f : Face) : Bool :=
  decide (f∉s) && (edges f).all (fun e => c.get e < capAt r e)

def smaller (a b : List Face) : List Face := if b.length<a.length then b else a

def choices (r : Edge → Bool) (s : Finset Face) (c : Vector Nat 45) : List Edge → List Face
  | [] => (List.finRange 120).filter (fits r s c)
  | e::es =>
    let opts := fun v => (faces v).filter (fits r s c)
    (es.map opts).foldl smaller (opts e)

def test (r : Edge → Bool) (closed listed : Finset Face → Bool) : Nat → Finset Face → Bool
  | 0,s => !closed s || listed s
  | fuel+1,s =>
    let c := counts s
    let needEdges := (List.finRange 45).filter (need r c)
    if 3*(fuel+1)<needEdges.length then true
    else (choices r s c needEdges).all fun f => test r closed listed fuel (insert f s)

variable {r : Edge → Bool} {closed listed : Finset Face → Bool}

private theorem inc_mono {s t : Finset Face} (h : s⊆t) (e : Edge) : incident s e⊆incident t e :=
  Finset.filter_subset_filter _ h

private theorem inc_insert (s : Finset Face) (f : Face) (e : Edge) (he : e∈edges f)
    (hf : f∉s) : count (insert f s) e=count s e+1 := by
  unfold count incident
  rw [Finset.filter_insert,ite_eq_left he,Finset.card_insert_of_notMem]
  exact fun h => hf (Finset.mem_filter.mp h).1

private theorem capacity_le {t : Finset Face} (ht : ∀ e, Good r t e) (e : Edge) : count t e≤capAt r e := by
  have h := ht e
  cases hh : r e <;> simp [Good,hh,capAt] at h ⊢ <;> omega

private theorem fits_of_mem {s t : Finset Face} (st : s⊆t) (ht : ∀ e, Good r t e)
    {f : Face} (hf : f∈t) (hs : f∉s) : fits r s (counts s) f=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true hs,List.all_eq_true.mpr (fun e he => ?_)⟩
  have hsub := Finset.card_le_card (inc_mono (Finset.insert_subset hf st) e)
  change count (insert f s) e ≤ count t e at hsub
  rw [inc_insert _ _ _ he hs] at hsub
  have hh := capacity_le ht e
  simp only [counts,DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn,decide_eq_true_eq]
  omega

private theorem missing {α : Type*} [DecidableEq α] {s t : Finset α} (h : s.card<t.card) :
    ∃ f∈t, f∉s := by
  by_contra! hin
  exact (not_le_of_gt h) (Finset.card_le_card (fun i hi => hin i hi))

private theorem extra {s t : Finset Face} (st : s⊆t) (ht : ∀ e, Good r t e) (e : Edge)
    (hn : need r (counts s) e=true) : ∃ f∈t, f∉s ∧ e∈edges f := by
  have hlt : count s e<count t e := by
    have hle := Finset.card_le_card (inc_mono st e)
    change count s e≤count t e at hle
    have h := ht e
    cases hr : r e <;> simp [need,counts,DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn,Good,hr] at h hn <;> omega
  obtain ⟨f,hf₁,hf₂⟩ := missing hlt
  obtain ⟨htf,he⟩ := Finset.mem_filter.mp hf₁
  exact ⟨f,htf,fun hs => hf₂ (Finset.mem_filter.mpr ⟨hs,he⟩),he⟩

private theorem need_count {s t : Finset Face} (st : s⊆t) (ht : ∀ e, Good r t e) :
    ((List.finRange 45).filter (need r (counts s))).length≤3*(t.card-s.card) := by
  let N := (List.finRange 45).filter (need r (counts s))
  have subset : N.toFinset ⊆ (t\s).biUnion (fun f => (edges f).toFinset) := by
    intro e he
    obtain ⟨f,ft,fs,h⟩ := extra st ht e (List.mem_filter.mp (List.mem_toFinset.mp he)).2
    exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_sdiff.mpr ⟨ft,fs⟩,List.mem_toFinset.mpr h⟩
  have hcard : N.toFinset.card=N.length :=
    List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange 45))
  have h := (Finset.card_le_card subset).trans (Finset.card_biUnion_le)
  rw [hcard] at h
  have each (f : Face) : (edges f).toFinset.card=3 := (finiteShape.1 f).1
  simp only [each,Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset st] at h
  simpa [Nat.mul_comm] using h

private theorem keep_option {P : Face → Prop} (st : List (List Face)) (head : List Face)
    (hh : ∃ f∈head,P f) (hs : ∀ l∈st,∃ f∈l,P f) : ∃ f∈st.foldl smaller head,P f := by
  induction st generalizing head with
  | nil => exact hh
  | cons l st ih =>
    apply ih _ _ (fun t h => hs t (.tail _ h))
    unfold smaller
    split
    · exact hs l (.head _)
    · exact hh

theorem complete (fuel : Nat) {s t : Finset Face} (st : s⊆t) (ht : ∀ e, Good r t e)
    (hc : closed t=true) (n : t.card=s.card+fuel) (ok : test r closed listed fuel s=true) : listed t=true := by
  induction fuel generalizing s with
  | zero =>
    have eq := Finset.eq_of_subset_of_card_le st (by omega)
    subst s
    simpa [test,hc] using ok
  | succ fuel ih =>
    let c := counts s
    let N := (List.finRange 45).filter (need r c)
    have count : ¬3*(fuel+1)<N.length := by have := need_count st ht; dsimp [N,c]; omega
    have hcheck : (choices r s c N).all (fun f => test r closed listed fuel (insert f s))=true := by
      simpa [test,N,c,count] using ok
    have opt (e : Edge) (he : e∈N) : ∃ f∈(faces e).filter (fits r s c), f∈t ∧ f∉s := by
      obtain ⟨f,ft,fs,ef⟩ := extra st ht e (List.mem_filter.mp he).2
      exact ⟨f,List.mem_filter.mpr ⟨(finiteShape.2.1 e f).2.mpr ef,fits_of_mem st ht ft fs⟩,ft,fs⟩
    have next : ∃ f∈choices r s c N, f∈t ∧ f∉s := by
      cases hN : N with
      | nil =>
        obtain ⟨f,ft,fs⟩ := missing (show s.card<t.card by omega)
        exact ⟨f,List.mem_filter.mpr ⟨List.mem_finRange _,fits_of_mem st ht ft fs⟩,ft,fs⟩
      | cons e es =>
        apply keep_option _ _ (opt e (by rw [hN]; simp))
        intro ls hls
        obtain ⟨e',he',rfl⟩ := List.mem_map.mp hls
        exact opt e' (by rw [hN]; exact .tail _ he')
    obtain ⟨f,hf,ft,fs⟩ := next
    exact ih (Finset.insert_subset ft st) (by rw [Finset.card_insert_of_notMem fs]; omega)
      (List.all_eq_true.mp hcheck _ hf)

end Search

abbrev test := Search.test rim closed listed

theorem search_complete (fuel : Nat) {s t : Finset Face} (st : s⊆t) (ht : Shape t)
    (n : t.card=s.card+fuel) (ok : test fuel s=true) : listed t=true :=
  Search.complete fuel st ht.incidence ht.closed n ok

private def rimArr : Array Bool := Array.ofFn fun e : Edge => rim e
private def pairHas8 : Array Bool := Array.ofFn fun e : Edge => decide ((8 : Label) ∈ pair e)
private def pairHas9 : Array Bool := Array.ofFn fun e : Edge => decide ((9 : Label) ∈ pair e)
private def edgesArr : Array (List Nat) := Array.ofFn fun f : Face => (edges f).map Fin.val
private def facesArr : Array (List Nat) := Array.ofFn fun e : Edge => (faces e).map Fin.val
private def directActions : List Action := actions.filter (!·.reverse)
private def maskArr : Array (Array Nat) :=
  directActions.toArray.map fun g => Array.ofFn fun f : Face => (lookup g).get f
private def coreOpts : Array Nat := coreOptions.toArray

private def RepSet (lo hi : UInt64) (s : Finset Face) : Prop :=
  ∀ f : Face, DiskCovering.N26.Lower.NativeKernel.censusHasBit lo hi f.val = decide (f ∈ s)

private def RepCnt (cnt : Array Nat) (s : Finset Face) : Prop :=
  cnt.size = 45 ∧ ∀ e : Edge, cnt.getD e.val 0 = count s e

private theorem u64_bit_eq (w : UInt64) (k : Nat) (hk : k < 64) :
    (((w >>> k.toUInt64) &&& 1) == 1) = w.toNat.testBit k := by
  have hkmod : k.toUInt64.toNat % 64 = k := by
    have hk64 : k < UInt64.size := lt_trans hk (by decide)
    rw [UInt64.toNat_ofNat_of_lt' hk64, Nat.mod_eq_of_lt hk]
  have hval : ((w >>> k.toUInt64) &&& 1).toNat = (w.toNat / 2 ^ k) % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hkmod, Nat.shiftRight_eq_div_pow]
    change (w.toNat / 2 ^ k) &&& 1 = (w.toNat / 2 ^ k) % 2
    exact Nat.and_one_is_mod _
  rw [Bool.eq_iff_iff, beq_iff_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  constructor
  · intro h
    have h1 := congrArg UInt64.toNat h
    rw [hval] at h1
    exact h1
  · intro h
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change ((w >>> k.toUInt64) &&& 1).toNat = 1
    rw [hval]
    exact h

private theorem u64_shl_testBit (a b : Nat) (ha : a < 64) :
    ((1 : UInt64) <<< a.toUInt64).toNat.testBit b = decide (b = a) := by
  have hamod : a.toUInt64.toNat % 64 = a := by
    have ha64 : a < UInt64.size := lt_trans ha (by decide)
    rw [UInt64.toNat_ofNat_of_lt' ha64, Nat.mod_eq_of_lt ha]
  have hpow : 2 ^ a < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) ha
  have htoNat : ((1 : UInt64) <<< a.toUInt64).toNat = 2 ^ a := by
    rw [UInt64.toNat_shiftLeft, hamod]
    change (1 <<< a) % 2 ^ 64 = 2 ^ a
    rw [Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt hpow]
  rw [htoNat, Nat.testBit_two_pow]
  exact decide_eq_decide.mpr eq_comm

private theorem censusHasBit_setBit (lo hi : UInt64) (f g : Face) :
    DiskCovering.N26.Lower.NativeKernel.censusHasBit (DiskCovering.N26.Lower.NativeKernel.censusSetBit lo hi f.val).1
      (DiskCovering.N26.Lower.NativeKernel.censusSetBit lo hi f.val).2 g.val =
      (decide (g = f) || DiskCovering.N26.Lower.NativeKernel.censusHasBit lo hi g.val) := by
  unfold DiskCovering.N26.Lower.NativeKernel.censusSetBit DiskCovering.N26.Lower.NativeKernel.censusHasBit
  by_cases hf : f.val < 64 <;> by_cases hg : g.val < 64
  · simp only [hf, hg, ↓reduceIte, u64_bit_eq _ _ hg, UInt64.toNat_or, Nat.testBit_or,
      u64_shl_testBit _ _ hf, Bool.or_comm]
    apply congrArg (· || _)
    exact decide_eq_decide.mpr Fin.ext_iff.symm
  · have hne : g ≠ f := fun h => hg (h ▸ hf)
    simp only [hf, hg, ↓reduceIte, hne, decide_false, Bool.false_or]
  · have hne : g ≠ f := fun h => hf (h ▸ hg)
    simp only [hf, hg, ↓reduceIte, hne, decide_false, Bool.false_or]
  · have hf' : f.val - 64 < 64 := by have := f.isLt; omega
    have hg' : g.val - 64 < 64 := by have := g.isLt; omega
    simp only [hf, hg, ↓reduceIte, u64_bit_eq _ _ hg', UInt64.toNat_or, Nat.testBit_or,
      u64_shl_testBit _ _ hf', Bool.or_comm]
    apply congrArg (· || _)
    exact decide_eq_decide.mpr ⟨fun h => Fin.ext (by omega), fun h => by subst h; rfl⟩

private theorem repSet_empty : RepSet 0 0 ∅ := by
  have h : ∀ f : Face, DiskCovering.N26.Lower.NativeKernel.censusHasBit 0 0 f.val = false := by decide
  intro f
  simp [h f]

private theorem repSet_insert {lo hi : UInt64} {s : Finset Face} (hs : RepSet lo hi s) (f : Face) :
    RepSet (DiskCovering.N26.Lower.NativeKernel.censusSetBit lo hi f.val).1
      (DiskCovering.N26.Lower.NativeKernel.censusSetBit lo hi f.val).2 (insert f s) := by
  intro g
  rw [censusHasBit_setBit, hs g]
  simp only [Finset.mem_insert]
  exact (Bool.decide_or _ _).symm

private theorem repCnt_empty : RepCnt (Array.replicate 45 0) ∅ := by
  refine ⟨by simp, fun e => ?_⟩
  simp [count, incident, Array.getD_eq_getD_getElem?, e.isLt]

private theorem edges_nodup (f : Face) : (edges f).Nodup := by
  unfold edges edgesVec
  rw [DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn]
  exact List.Nodup.filter _ (List.nodup_finRange 45)

private theorem censusIncEdges_spec (es : List Edge) (hnd : es.Nodup) (cnt : Array Nat) (hsz : cnt.size = 45) :
    let cnt' := DiskCovering.N26.Lower.NativeKernel.censusIncEdges cnt (es.map Fin.val)
    cnt'.size = 45 ∧ ∀ e : Edge, cnt'.getD e.val 0 = cnt.getD e.val 0 + (if e ∈ es then 1 else 0) := by
  induction es generalizing cnt with
  | nil =>
    exact ⟨hsz, fun e => by simp [DiskCovering.N26.Lower.NativeKernel.censusIncEdges]⟩
  | cons a rest ih =>
    obtain ⟨ha_not, hnd'⟩ := List.nodup_cons.mp hnd
    have ha_lt : a.val < cnt.size := hsz.symm ▸ a.isLt
    let cnt1 := cnt.set! a.val (cnt.getD a.val 0 + 1)
    have hsz1 : cnt1.size = 45 := by simp [cnt1, hsz]
    have hnext := ih hnd' cnt1 hsz1
    refine ⟨hnext.1, fun e => ?_⟩
    change (DiskCovering.N26.Lower.NativeKernel.censusIncEdges cnt1 (rest.map Fin.val)).getD e.val 0 = _
    rw [hnext.2 e]
    have he_lt0 : e.val < cnt.size := hsz.symm ▸ e.isLt
    have hget1 : cnt1.getD e.val 0 = cnt.getD e.val 0 + (if e = a then 1 else 0) := by
      simp only [cnt1, Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds, ha_lt, ↓reduceIte]
      by_cases hea : e = a
      · subst hea; simp [ha_lt]
      · have hne : a.val ≠ e.val := fun h => hea (Fin.ext h.symm)
        simp [hne, hea, he_lt0]
    rw [hget1]
    by_cases hea : e = a
    · subst hea; simp [ha_not]
    · simp [hea, List.mem_cons]

private theorem count_insert_eq {s : Finset Face} {f : Face} (hf : f ∉ s) (e : Edge) :
    count (insert f s) e = count s e + (if e ∈ edges f then 1 else 0) := by
  unfold count incident
  rw [Finset.filter_insert]
  split_ifs with he
  · rw [Finset.card_insert_of_notMem (fun h => hf (Finset.mem_filter.mp h).1)]
  · simp

private theorem array_ofFn_getD {n : Nat} {α : Type} (f : Fin n → α) (d : α) (i : Fin n) :
    (Array.ofFn f).getD i.val d = f i := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]

private theorem rimArr_getD (e : Edge) : rimArr.getD e.val false = rim e :=
  array_ofFn_getD (fun x : Edge => rim x) false e

private theorem pairHas8_getD (e : Edge) : pairHas8.getD e.val false = decide ((8 : Label) ∈ pair e) :=
  array_ofFn_getD (fun x : Edge => decide ((8 : Label) ∈ pair x)) false e

private theorem pairHas9_getD (e : Edge) : pairHas9.getD e.val false = decide ((9 : Label) ∈ pair e) :=
  array_ofFn_getD (fun x : Edge => decide ((9 : Label) ∈ pair x)) false e

private theorem edgesArr_getD (f : Face) : edgesArr.getD f.val [] = (edges f).map Fin.val :=
  array_ofFn_getD (fun x : Face => (edges x).map Fin.val) [] f

private theorem facesArr_getD (e : Edge) : facesArr.getD e.val [] = (faces e).map Fin.val :=
  array_ofFn_getD (fun x : Edge => (faces x).map Fin.val) [] e

private theorem repCnt_insert {cnt : Array Nat} {s : Finset Face} (hc : RepCnt cnt s)
    {f : Face} (hf : f ∉ s) :
    RepCnt (DiskCovering.N26.Lower.NativeKernel.censusIncEdges cnt (edgesArr.getD f.val [])) (insert f s) := by
  rw [edgesArr_getD]
  have h := censusIncEdges_spec (edges f) (edges_nodup f) cnt hc.1
  refine ⟨h.1, fun e => ?_⟩
  rw [h.2 e, hc.2 e, count_insert_eq hf e]

private theorem list_all_congr {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.all_cons, h a (.head _), ih (fun x hx => h x (.tail _ hx))]

private theorem list_filter_congr {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filter_cons, h a (.head _), ih (fun x hx => h x (.tail _ hx))]

private theorem finRange_drop_cons (N r : Nat) (hr : r + 1 ≤ N) :
    (List.finRange N).drop (N - (r + 1)) =
      ⟨N - (r + 1), by omega⟩ :: (List.finRange N).drop (N - r) := by
  have hlt : N - (r + 1) < (List.finRange N).length := by simp; omega
  rw [List.drop_eq_getElem_cons hlt, List.getElem_finRange]
  congr 1
  rw [show N - (r + 1) + 1 = N - r by omega]

private theorem censusFits_eq {lo hi : UInt64} {cnt : Array Nat} {s : Finset Face}
    (hs : RepSet lo hi s) (hc : RepCnt cnt s) (f : Face) :
    DiskCovering.N26.Lower.NativeKernel.censusFits rimArr edgesArr lo hi cnt f.val = Search.fits rim s (counts s) f := by
  unfold DiskCovering.N26.Lower.NativeKernel.censusFits Search.fits Search.capAt
  rw [hs f, edgesArr_getD, List.all_map]
  apply congrArg₂ Bool.and
  · cases h : decide (f ∈ s)
    · have hnot : f ∉ s := of_decide_eq_false h
      simp [hnot]
    · have hmem : f ∈ s := of_decide_eq_true h
      simp [hmem]
  · apply list_all_congr
    intro e _
    simp only [Function.comp_apply, hc.2 e, rimArr_getD, counts, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn]

private theorem censusNeed_eq {cnt : Array Nat} {s : Finset Face} (hc : RepCnt cnt s) (e : Edge) :
    DiskCovering.N26.Lower.NativeKernel.censusNeed rimArr cnt e.val = Search.need rim (counts s) e := by
  unfold DiskCovering.N26.Lower.NativeKernel.censusNeed Search.need
  simp only [rimArr_getD, hc.2 e, counts, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn]

private theorem censusNeedEdgesAux_eq {cnt : Array Nat} {s : Finset Face} (hc : RepCnt cnt s)
    (r : Nat) (hr : r ≤ 45) :
    DiskCovering.N26.Lower.NativeKernel.censusNeedEdgesAux rimArr cnt r =
      (((List.finRange 45).drop (45 - r)).filter (Search.need rim (counts s))).map Fin.val := by
  induction r with
  | zero =>
    have hnil : (List.finRange 45).drop 45 = [] := List.drop_eq_nil_of_le (by simp)
    simp [DiskCovering.N26.Lower.NativeKernel.censusNeedEdgesAux, hnil]
  | succ r ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.censusNeedEdgesAux, finRange_drop_cons 45 r hr, List.filter_cons,
      censusNeed_eq hc ⟨45 - (r + 1), by omega⟩, ih (by omega)]
    cases Search.need rim (counts s) ⟨45 - (r + 1), by omega⟩ <;> simp

private theorem censusAllFacesFitAux_eq {lo hi : UInt64} {cnt : Array Nat} {s : Finset Face}
    (hs : RepSet lo hi s) (hc : RepCnt cnt s) (r : Nat) (hr : r ≤ 120) :
    DiskCovering.N26.Lower.NativeKernel.censusAllFacesFitAux rimArr edgesArr lo hi cnt r =
      (((List.finRange 120).drop (120 - r)).filter (Search.fits rim s (counts s))).map Fin.val := by
  induction r with
  | zero =>
    have hnil : (List.finRange 120).drop 120 = [] := List.drop_eq_nil_of_le (by simp)
    simp [DiskCovering.N26.Lower.NativeKernel.censusAllFacesFitAux, hnil]
  | succ r ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.censusAllFacesFitAux, finRange_drop_cons 120 r hr, List.filter_cons,
      censusFits_eq hs hc ⟨120 - (r + 1), by omega⟩, ih (by omega)]
    cases Search.fits rim s (counts s) ⟨120 - (r + 1), by omega⟩ <;> simp

private theorem foldl_smaller_map (ls : List (List Face)) (init : List Face) :
    (ls.map (List.map Fin.val)).foldl DiskCovering.N26.Lower.NativeKernel.censusSmaller (init.map Fin.val) =
      (ls.foldl Search.smaller init).map Fin.val := by
  induction ls generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hstep : DiskCovering.N26.Lower.NativeKernel.censusSmaller (init.map Fin.val) (a.map Fin.val) =
        (Search.smaller init a).map Fin.val := by
      unfold DiskCovering.N26.Lower.NativeKernel.censusSmaller Search.smaller
      simp only [List.length_map]
      split_ifs <;> rfl
    rw [hstep, ih]

private theorem censusChoices_eq {lo hi : UInt64} {cnt : Array Nat} {s : Finset Face}
    (hs : RepSet lo hi s) (hc : RepCnt cnt s) (es : List Edge) :
    DiskCovering.N26.Lower.NativeKernel.censusChoices rimArr edgesArr facesArr lo hi cnt (es.map Fin.val) =
      (Search.choices rim s (counts s) es).map Fin.val := by
  cases es with
  | nil =>
    simp only [List.map_nil]
    unfold DiskCovering.N26.Lower.NativeKernel.censusChoices Search.choices
    have h := censusAllFacesFitAux_eq hs hc 120 (le_refl 120)
    simpa only [Nat.sub_self, List.drop_zero] using h
  | cons e es =>
    simp only [List.map_cons, DiskCovering.N26.Lower.NativeKernel.censusChoices, Search.choices]
    have hopts (v : Edge) :
        (facesArr.getD v.val []).filter (DiskCovering.N26.Lower.NativeKernel.censusFits rimArr edgesArr lo hi cnt) =
          ((faces v).filter (Search.fits rim s (counts s))).map Fin.val := by
      rw [facesArr_getD, List.filter_map]
      apply congrArg (List.map Fin.val)
      apply list_filter_congr
      intro f _
      exact censusFits_eq hs hc f
    have hmap : (es.map Fin.val).map (fun v =>
          (facesArr.getD v []).filter (DiskCovering.N26.Lower.NativeKernel.censusFits rimArr edgesArr lo hi cnt)) =
        (es.map (fun v => (faces v).filter (Search.fits rim s (counts s)))).map (List.map Fin.val) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro v _
      exact hopts v
    rw [hmap, hopts e, foldl_smaller_map]

private theorem choices_fits (s : Finset Face) (es : List Edge) {f : Face}
    (hf : f ∈ Search.choices rim s (counts s) es) : Search.fits rim s (counts s) f = true := by
  cases es with
  | nil => exact (List.mem_filter.mp hf).2
  | cons e es =>
    have hfold : ∀ (ls : List (List Face)) (init : List Face),
        (∀ x ∈ init, Search.fits rim s (counts s) x = true) →
        (∀ l ∈ ls, ∀ x ∈ l, Search.fits rim s (counts s) x = true) →
        ∀ x ∈ ls.foldl Search.smaller init, Search.fits rim s (counts s) x = true := by
      intro ls
      induction ls with
      | nil => intro init hinit _; exact hinit
      | cons l ls ih =>
        intro init hinit hall
        simp only [List.foldl_cons]
        apply ih _ _ (fun m hm => hall m (.tail _ hm))
        unfold Search.smaller
        split_ifs
        · exact hall l (.head _)
        · exact hinit
    exact hfold _ _ (fun x hx => (List.mem_filter.mp hx).2)
      (fun l hl x hx => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
        exact (List.mem_filter.mp hx).2) f hf

private theorem censusCheckIncidenceAux_eq {cnt : Array Nat} {s : Finset Face} (hc : RepCnt cnt s)
    (r : Nat) (hr : r ≤ 45) :
    DiskCovering.N26.Lower.NativeKernel.censusCheckIncidenceAux rimArr cnt r =
      ((List.finRange 45).drop (45 - r)).all (fun e =>
        if rim e then (counts s).get e == 1 else (counts s).get e == 0 || (counts s).get e == 2) := by
  induction r with
  | zero =>
    have hnil : (List.finRange 45).drop 45 = [] := List.drop_eq_nil_of_le (by simp)
    simp [DiskCovering.N26.Lower.NativeKernel.censusCheckIncidenceAux, hnil]
  | succ r ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.censusCheckIncidenceAux, finRange_drop_cons 45 r hr, List.all_cons, ih (by omega)]
    congr 1
    set e : Edge := ⟨45 - (r + 1), by omega⟩
    change (if rimArr.getD e.val false then cnt.getD e.val 0 == 1 else cnt.getD e.val 0 == 0 || cnt.getD e.val 0 == 2) = _
    simp only [rimArr_getD, hc.2 e, counts, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn]

private theorem censusCheckTrianglesAux_eq {lo hi : UInt64} {cnt : Array Nat} {s : Finset Face}
    (hs : RepSet lo hi s) (hc : RepCnt cnt s) (r : Nat) (hr : r ≤ 120) :
    DiskCovering.N26.Lower.NativeKernel.censusCheckTrianglesAux edgesArr lo hi cnt r =
      ((List.finRange 120).drop (120 - r)).all (fun f =>
        !((edges f).all (fun e => 0 < (counts s).get e)) || decide (f ∈ s)) := by
  induction r with
  | zero =>
    have hnil : (List.finRange 120).drop 120 = [] := List.drop_eq_nil_of_le (by simp)
    simp [DiskCovering.N26.Lower.NativeKernel.censusCheckTrianglesAux, hnil]
  | succ r ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.censusCheckTrianglesAux, finRange_drop_cons 120 r hr, List.all_cons, ih (by omega)]
    congr 1
    set f : Face := ⟨120 - (r + 1), by omega⟩
    change (!((edgesArr.getD f.val []).all fun e => decide (0 < cnt.getD e 0)) ||
      DiskCovering.N26.Lower.NativeKernel.censusHasBit lo hi f.val) = _
    rw [hs f, edgesArr_getD, List.all_map]
    apply congrArg (· || decide (f ∈ s))
    apply congrArg (!·)
    apply list_all_congr
    intro e _
    simp only [Function.comp_apply, hc.2 e, counts, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn]

private theorem censusDegreeAux_eq (pairHas : Array Bool) (v : Label)
    (hph : ∀ e : Edge, pairHas.getD e.val false = decide (v ∈ pair e))
    {cnt : Array Nat} {s : Finset Face} (hc : RepCnt cnt s) (r : Nat) (hr : r ≤ 45) (acc : Nat) :
    DiskCovering.N26.Lower.NativeKernel.censusDegreeAux pairHas cnt r acc =
      acc + (((List.finRange 45).drop (45 - r)).filter fun e => decide (v ∈ pair e ∧ 0 < count s e)).length := by
  induction r generalizing acc with
  | zero =>
    have hnil : (List.finRange 45).drop 45 = [] := List.drop_eq_nil_of_le (by simp)
    simp [DiskCovering.N26.Lower.NativeKernel.censusDegreeAux, hnil]
  | succ r ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.censusDegreeAux, finRange_drop_cons 45 r hr, List.filter_cons, ih (by omega)]
    set e : Edge := ⟨45 - (r + 1), by omega⟩
    have hcond : (pairHas.getD e.val false && decide (0 < cnt.getD e.val 0)) =
        decide (v ∈ pair e ∧ 0 < count s e) := by
      rw [hph e, hc.2 e]
      exact (Bool.decide_and _ _).symm
    change (if pairHas.getD e.val false && decide (0 < cnt.getD e.val 0) then acc + 1 else acc) + _ = _
    rw [hcond]
    cases decide (v ∈ pair e ∧ 0 < count s e)
    · simp
    · simp; omega

private theorem censusClosed_eq {lo hi : UInt64} {cnt : Array Nat} {s : Finset Face}
    (hs : RepSet lo hi s) (hc : RepCnt cnt s) :
    DiskCovering.N26.Lower.NativeKernel.censusClosed rimArr pairHas8 pairHas9 edgesArr lo hi cnt = closed s := by
  unfold DiskCovering.N26.Lower.NativeKernel.censusClosed closed
  have h1 := censusCheckIncidenceAux_eq hc 45 (le_refl 45)
  have h2 := censusCheckTrianglesAux_eq hs hc 120 (le_refl 120)
  have h8 := censusDegreeAux_eq pairHas8 8 pairHas8_getD hc 45 (le_refl 45) 0
  have h9 := censusDegreeAux_eq pairHas9 9 pairHas9_getD hc 45 (le_refl 45) 0
  simp only [Nat.sub_self, List.drop_zero, zero_add] at h1 h2 h8 h9
  change (DiskCovering.N26.Lower.NativeKernel.censusCheckIncidenceAux rimArr cnt 45 &&
    DiskCovering.N26.Lower.NativeKernel.censusCheckTrianglesAux edgesArr lo hi cnt 120 &&
    decide (decide (4 ≤ DiskCovering.N26.Lower.NativeKernel.censusDegreeAux pairHas8 cnt 45 0) &&
      decide (4 ≤ DiskCovering.N26.Lower.NativeKernel.censusDegreeAux pairHas9 cnt 45 0) = true)) = _
  rw [h1, h2, h8, h9, Bool.and_assoc]
  apply congrArg₂ Bool.and rfl
  apply congrArg₂ Bool.and rfl
  change decide (decide (4 ≤ degree s 8) && decide (4 ≤ degree s 9) = true) =
    decide (4 ≤ degree s 8 ∧ 4 ≤ degree s 9)
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true]

private theorem censusEncodeActionAux_testBit (g : Action) {lo hi : UInt64} {s : Finset Face}
    (hs : RepSet lo hi s) (r : Nat) (hr : r ≤ 120) (acc j : Nat) :
    (DiskCovering.N26.Lower.NativeKernel.censusEncodeActionAux (Array.ofFn fun f : Face => (lookup g).get f) lo hi r acc).testBit j =
      (acc.testBit j || ((List.finRange 120).drop (120 - r)).any fun f =>
        decide (f ∈ s) && ((lookup g).get f).testBit j) := by
  induction r generalizing acc with
  | zero =>
    have hnil : (List.finRange 120).drop 120 = [] := List.drop_eq_nil_of_le (by simp)
    simp [DiskCovering.N26.Lower.NativeKernel.censusEncodeActionAux, hnil]
  | succ r ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.censusEncodeActionAux, finRange_drop_cons 120 r hr, List.any_cons, ih (by omega)]
    set f : Face := ⟨120 - (r + 1), by omega⟩
    have hget : (Array.ofFn fun x : Face => (lookup g).get x).getD f.val 0 = (lookup g).get f :=
      array_ofFn_getD (fun x : Face => (lookup g).get x) 0 f
    change ((if DiskCovering.N26.Lower.NativeKernel.censusHasBit lo hi f.val then
      acc ||| (Array.ofFn fun x : Face => (lookup g).get x).getD f.val 0 else acc).testBit j || _) = _
    rw [hs f, hget]
    cases decide (f ∈ s)
    · simp
    · simp [Nat.testBit_or, Bool.or_assoc]

private theorem censusEncodeAction_eq (g : Action) {lo hi : UInt64} {s : Finset Face}
    (hs : RepSet lo hi s) :
    DiskCovering.N26.Lower.NativeKernel.censusEncodeActionAux (Array.ofFn fun f : Face => (lookup g).get f) lo hi 120 0 =
      encoded g s := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [censusEncodeActionAux_testBit g hs 120 (le_refl 120) 0 j]
  simp only [Nat.sub_self, List.drop_zero, Nat.zero_testBit, Bool.false_or]
  rw [Bool.eq_iff_iff, List.any_eq_true, encoded, DiskCovering.Exact.Certificate.FiniteBitset.foldUnion,
    DiskCovering.Exact.Certificate.FiniteBitset.testBit_fold_lor]
  constructor
  · rintro ⟨f, _, h⟩
    obtain ⟨hf, hb⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨f, of_decide_eq_true hf, hb⟩
  · rintro ⟨f, hf, hb⟩
    exact ⟨f, List.mem_finRange f, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hf, hb⟩⟩

private theorem maskArr_size : maskArr.size = directActions.length := by
  simp only [maskArr, Array.size_map, List.size_toArray]

private theorem censusListedAux_eq {lo hi : UInt64} {s : Finset Face} (hs : RepSet lo hi s)
    (r : Nat) (hr : r ≤ maskArr.size) :
    DiskCovering.N26.Lower.NativeKernel.censusListedAux maskArr coreOpts lo hi r =
      (directActions.drop (directActions.length - r)).any (fun g => decide (encoded g s ∈ coreOptions)) := by
  induction r with
  | zero =>
    have hnil : directActions.drop directActions.length = [] := List.drop_eq_nil_of_le (le_refl _)
    simp only [DiskCovering.N26.Lower.NativeKernel.censusListedAux, Nat.sub_zero, hnil, List.any_nil]
  | succ r ih =>
    have hhr : r + 1 ≤ directActions.length := maskArr_size ▸ hr
    have hlt : directActions.length - (r + 1) < directActions.length := by omega
    have hdrop : directActions.drop (directActions.length - (r + 1)) =
        directActions[directActions.length - (r + 1)] :: directActions.drop (directActions.length - r) := by
      rw [List.drop_eq_getElem_cons hlt]
      congr 1
      rw [show directActions.length - (r + 1) + 1 = directActions.length - r by omega]
    have hrow : maskArr.getD (maskArr.size - (r + 1)) #[] =
        Array.ofFn fun f : Face => (lookup directActions[directActions.length - (r + 1)]).get f := by
      rw [maskArr_size]
      have hlt' : directActions.length - (r + 1) < maskArr.size := maskArr_size ▸ hlt
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some]
      simp only [maskArr, Array.getElem_map, List.getElem_toArray]
    have hfirst : coreOpts.any (· ==
        DiskCovering.N26.Lower.NativeKernel.censusEncodeActionAux (maskArr.getD (maskArr.size - (r + 1)) #[]) lo hi 120 0) =
        decide (encoded directActions[directActions.length - (r + 1)] s ∈ coreOptions) := by
      rw [hrow, censusEncodeAction_eq _ hs]
      rw [Bool.eq_iff_iff, coreOpts, Array.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi, hbeq⟩
        have hi' : i < coreOptions.length := by simpa only [List.size_toArray] using hi
        have heq : coreOptions[i]'hi' = encoded directActions[directActions.length - (r + 1)] s :=
          beq_iff_eq.mp (by simpa only [List.getElem_toArray] using hbeq)
        rw [← heq]
        exact List.getElem_mem hi'
      · intro hmem
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨i, by simpa only [List.size_toArray] using hi,
          beq_iff_eq.mpr (by simpa only [List.getElem_toArray] using heq)⟩
    rw [DiskCovering.N26.Lower.NativeKernel.censusListedAux, hdrop, List.any_cons]
    exact congrArg₂ Bool.or hfirst (ih (by omega))

private theorem censusListed_eq {lo hi : UInt64} {s : Finset Face} (hs : RepSet lo hi s) :
    DiskCovering.N26.Lower.NativeKernel.censusListedAux maskArr coreOpts lo hi maskArr.size = listed s := by
  rw [censusListedAux_eq hs maskArr.size (le_refl _)]
  rw [maskArr_size, Nat.sub_self, List.drop_zero, directActions, listed]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨g, hg, hmem⟩
    obtain ⟨hga, hnr⟩ := List.mem_filter.mp hg
    exact ⟨g, hga, Bool.and_eq_true_iff.mpr ⟨hnr, hmem⟩⟩
  · rintro ⟨g, hga, h⟩
    obtain ⟨hnr, hmem⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨g, List.mem_filter.mpr ⟨hga, hnr⟩, hmem⟩

private theorem censusTestAux_eq (fuel : Nat) :
    ∀ {lo hi : UInt64} {cnt : Array Nat} {s : Finset Face},
      RepSet lo hi s → RepCnt cnt s →
      DiskCovering.N26.Lower.NativeKernel.censusTestAux rimArr pairHas8 pairHas9 edgesArr facesArr maskArr coreOpts
        fuel lo hi cnt = test fuel s := by
  induction fuel with
  | zero =>
    intro lo hi cnt s hs hc
    unfold DiskCovering.N26.Lower.NativeKernel.censusTestAux test Search.test
    rw [censusClosed_eq hs hc, censusListed_eq hs]
  | succ fuel ih =>
    intro lo hi cnt s hs hc
    unfold DiskCovering.N26.Lower.NativeKernel.censusTestAux test Search.test
    simp only []
    have hneed := censusNeedEdgesAux_eq hc 45 (le_refl 45)
    simp only [Nat.sub_self, List.drop_zero] at hneed
    rw [hneed, List.length_map]
    split_ifs with hcut
    · rfl
    · rw [censusChoices_eq hs hc, List.all_map]
      apply list_all_congr
      intro f hf
      simp only [Function.comp_apply]
      have hfit := choices_fits s _ hf
      have hfnot : f ∉ s := of_decide_eq_true (Bool.and_eq_true_iff.mp hfit).1
      exact ih (repSet_insert hs f) (repCnt_insert hc hfnot)

private theorem censusTest_eq :
    DiskCovering.N26.Lower.NativeKernel.censusTest rimArr pairHas8 pairHas9 edgesArr facesArr maskArr coreOpts =
      test 10 ∅ :=
  censusTestAux_eq 10 repSet_empty repCnt_empty

set_option maxRecDepth 100000 in
private theorem censusTest_ok :
    DiskCovering.N26.Lower.NativeKernel.censusTest rimArr pairHas8 pairHas9 edgesArr facesArr maskArr coreOpts = true := by
  native_decide

theorem all_shapes_checked : test 10 ∅=true :=
  censusTest_eq.symm.trans censusTest_ok

theorem orbit_of_shape {s : Finset Face} (h : Shape s) :
    ∃ g∈actions, g.reverse=false ∧ encoded g s∈coreOptions := by
  obtain ⟨g,hg,he⟩ := List.any_eq_true.mp (search_complete 10 (Finset.empty_subset s) h (by simp [h.size]) all_shapes_checked)
  obtain ⟨hs,member⟩ := Bool.and_eq_true_iff.mp he
  exact ⟨g,hg,by simpa using hs,of_decide_eq_true member⟩

end DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform.Census
