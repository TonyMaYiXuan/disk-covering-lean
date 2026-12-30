module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansDominance
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitWords
public import DiskCovering.N29.Lower.NativeKernel
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes
open DiskCovering.Exact.Certificate
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans DiskCovering.N29.Lower.B17.B17Unit22 Fan.B17Unit22.FanProduct

theorem below_meet {n:Nat} (f:Fin (n+1)→Int) (v:Int) (all:∀ j,v≤f j):v≤meet f:=
  Fan.B17Unit22.FanProduct.le_meet f v all

theorem attained {n:Nat} (f:Fin (n+1)→Int):∃ j,meet f=f j:=by
  obtain ⟨j,_,h⟩:=Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨j,le_antisymm (meet_le f j) (below_meet f _ (fun k=>h k (Finset.mem_univ k)))⟩

theorem compose_value {n:Nat} (A B:Matrix n) (i k:Fin (n+1)):
    value (compose A B) i k=meet (fun j=>value A i j+value B j k):=by
  change ((Vector.ofFn fun (i' : Fin (n+1)) => Vector.ofFn fun (k' : Fin (n+1)) =>
    meet (fun j => value A i' j+value B j k'))[i.val])[k.val]=_
  simp only [Vector.getElem_ofFn]

theorem product_assoc {n:Nat} (A B C:Matrix n):compose (compose A B) C=compose A (compose B C):=by
  apply Vector.ext;intro i hi;apply Vector.ext;intro k hk
  let a:Fin (n+1):=⟨i,hi⟩;let b:Fin (n+1):=⟨k,hk⟩
  change value (compose (compose A B) C) a b=value (compose A (compose B C)) a b
  apply le_antisymm
  · obtain ⟨j,jbest⟩:=attained (fun j=>value A a j+value (compose B C) j b)
    rw [←compose_value A (compose B C) a b] at jbest
    obtain ⟨t,tbest⟩:=attained (fun t=>value B j t+value C t b)
    rw [←compose_value B C j b] at tbest
    linarith only [jbest,tbest,compose_le (compose A B) C a t b,compose_le A B a j t]
  · obtain ⟨t,tbest⟩:=attained (fun t=>value (compose A B) a t+value C t b)
    rw [←compose_value (compose A B) C a b] at tbest
    obtain ⟨j,jbest⟩:=attained (fun j=>value A a j+value B j t)
    rw [←compose_value A B a t] at jbest
    linarith only [jbest,tbest,compose_le A (compose B C) a j b,compose_le B C j t b]

theorem product_append {n:Nat} (a b:Matrix n) (xs ys:List (Matrix n)):
    compose (accumulate a xs) (accumulate b ys)=accumulate a (xs++b::ys):=by
  induction xs generalizing a with
  | nil=>rfl
  | cons x tail ih=>
    change compose (compose a (accumulate x tail)) (accumulate b ys)=compose a (accumulate x (tail++b::ys))
    rw [product_assoc,ih]

abbrev Flags:=List Bool
abbrev Route:=List Flags
def cost (seams:Bool):Route→Int
  | []=>0
  | a::as=>lower (quoteFor seams a) (as.map (quoteFor seams))
def signature (w:List Int):Route:=(groups w).map (flags w)
theorem cost_lap (seams:Bool) (w:List Int):cost seams (signature w)=lapFor seams w:=by
  cases eq:groups w <;> simp [cost,signature,lapFor,eq,List.map_map,Function.comp_def]
def digit (fs:Flags):Nat:=fs.foldl (fun n b=>2*n+b.toNat) 1
def key (p:Route):Nat:=p.foldl (fun v f=>16*v+digit f) 1
def undigit (v:Nat):Flags:=
  if v<4 then [v.testBit 0] else if v<8 then [v.testBit 1,v.testBit 0]
  else [v.testBit 2,v.testBit 1,v.testBit 0]
def unkeyAux:Nat→Nat→Route
  | 0,_=>[]
  | n+1,v=>if v≤1 then [] else unkeyAux n (v/16)++[undigit (v%16)]
def unkey (v:Nat):Route:=unkeyAux 10 v

def toFlat64 (A : Matrix 63) : Array Int :=
  Array.ofFn fun idx : Fin 4096 =>
    value A ⟨idx.val / 64, by have := idx.isLt; omega⟩ ⟨idx.val % 64, by omega⟩

def fromFlat64 (a : Array Int) : Matrix 63 :=
  Vector.ofFn fun i : Fin 64 =>
    Vector.ofFn fun k : Fin 64 => a.getD (i.val * 64 + k.val) 0

private theorem value_fromFlat64 (a : Array Int) (i k : Fin 64) :
    value (fromFlat64 a) i k = a.getD (i.val * 64 + k.val) 0 := by
  change ((Vector.ofFn fun i' : Fin 64 => Vector.ofFn fun k' : Fin 64 => a.getD (i'.val * 64 + k'.val) 0)[i.val])[k.val] = _
  simp only [Vector.getElem_ofFn]

theorem fromFlat64_toFlat64 (A : Matrix 63) : fromFlat64 (toFlat64 A) = A := by
  apply Vector.ext; intro i hi; apply Vector.ext; intro k hk
  change value (fromFlat64 (toFlat64 A)) ⟨i, hi⟩ ⟨k, hk⟩ = value A ⟨i, hi⟩ ⟨k, hk⟩
  rw [value_fromFlat64]
  unfold toFlat64
  have hidx : i * 64 + k < 4096 := by omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hidx, Option.getD_some]
  congr 1 <;> apply Fin.ext <;> dsimp only <;> omega

private theorem forIn_list_yield_eq {α β : Type} (xs : List α) (init : β) (step : α → β → β) :
    (forIn (m := Id) xs init fun x b => pure (ForInStep.yield (step x b))) =
      xs.foldl (fun b x => step x b) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simpa [List.foldl_cons] using ih (step x init)

private theorem foldl_min_spec {α : Type} (xs : List α) (init : Int) (f : α → Int) :
    let m := xs.foldl (fun b x => if f x < b then f x else b) init
    m ≤ init ∧ (∀ x ∈ xs, m ≤ f x) ∧ (∀ v, v ≤ init → (∀ x ∈ xs, v ≤ f x) → v ≤ m) := by
  induction xs generalizing init with
  | nil => exact ⟨le_refl _, by simp, fun _ h _ => h⟩
  | cons x xs ih =>
    have hstep_le_init : (if f x < init then f x else init) ≤ init := by
      split_ifs <;> omega
    have hstep_le_fx : (if f x < init then f x else init) ≤ f x := by
      split_ifs <;> omega
    obtain ⟨h1, h2, h3⟩ := ih (if f x < init then f x else init)
    refine ⟨h1.trans hstep_le_init, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h1.trans hstep_le_fx
      · exact h2 y hy'
    · intro v hv hall
      apply h3 v
      · split_ifs
        · exact hall x List.mem_cons_self
        · exact hv
      · intro y hy; exact hall y (List.mem_cons_of_mem _ hy)

private theorem foldl_push_spec (xs : List Nat) (acc : Array Int) (g : Nat → Int) :
    let out := xs.foldl (fun o k => o.push (g k)) acc
    out.size = acc.size + xs.length ∧
    (∀ idx, idx < acc.size → out.getD idx 0 = acc.getD idx 0) ∧
    (∀ m (hm : m < xs.length), out.getD (acc.size + m) 0 = g xs[m]) := by
  induction xs generalizing acc with
  | nil => exact ⟨by simp, fun _ _ => rfl, fun _ hm => by simp at hm⟩
  | cons x xs ih =>
    obtain ⟨hsz, hpre, hnew⟩ := ih (acc.push (g x))
    refine ⟨by simp [List.foldl_cons], ?_, ?_⟩
    · intro idx hidx
      rw [List.foldl_cons, hpre idx (by simp [Array.size_push]; omega)]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, show idx ≠ acc.size by omega]
    · intro m hm
      rw [List.foldl_cons]
      cases m with
      | zero =>
        rw [Nat.add_zero, hpre acc.size (by simp [Array.size_push])]
        simp [Array.getD_eq_getD_getElem?]
      | succ m' =>
        have hm' : m' < xs.length := by simpa using hm
        have heq : acc.size + (m' + 1) = (acc.push (g x)).size + m' := by
          simp [Array.size_push]; omega
        rw [heq, hnew m' hm']
        rfl

private theorem foldl_flat_push_spec (xs : List Nat) (acc : Array Int) (g : Nat → Nat → Int) :
    let out := xs.foldl (fun o i => (List.range' 0 64 1).foldl (fun o' k => o'.push (g i k)) o) acc
    out.size = acc.size + xs.length * 64 ∧
    (∀ idx, idx < acc.size → out.getD idx 0 = acc.getD idx 0) ∧
    (∀ m k (hm : m < xs.length) (_hk : k < 64), out.getD (acc.size + m * 64 + k) 0 = g xs[m] k) := by
  induction xs generalizing acc with
  | nil => exact ⟨by simp, fun _ _ => rfl, fun _ _ hm _ => by simp at hm⟩
  | cons x xs ih =>
    set mid := (List.range' 0 64 1).foldl (fun o' k => o'.push (g x k)) acc
    obtain ⟨hmsz, hmpre, hmnew⟩ := foldl_push_spec (List.range' 0 64 1) acc (g x)
    obtain ⟨hsz, hpre, hnew⟩ := ih mid
    have hmsz' : mid.size = acc.size + 64 := by simp [mid, List.length_range']
    refine ⟨by simp only [List.foldl_cons, List.length_cons]; rw [hsz, hmsz']; omega, ?_, ?_⟩
    · intro idx hidx
      rw [List.foldl_cons, hpre idx (by omega), hmpre idx hidx]
    · intro m k hm hk
      rw [List.foldl_cons]
      cases m with
      | zero =>
        rw [Nat.zero_mul, Nat.add_zero, hpre (acc.size + k) (by omega)]
        have h := hmnew k (by simpa [List.length_range'] using hk)
        rw [List.getElem_range'] at h
        simpa [mid, Nat.zero_add, Nat.one_mul] using h
      | succ m' =>
        have hm' : m' < xs.length := by simpa using hm
        have heq : acc.size + (m' + 1) * 64 + k = mid.size + m' * 64 + k := by omega
        rw [heq, hnew m' k hm' hk]
        rfl

def charge (A B:Matrix 63):Int:=meet (fun i=>meet (fun j=>value A i j+value B j i))

private theorem compose64Int_unfold (A B : Array Int) :
    DiskCovering.N29.Lower.NativeKernel.FanQuotesFast.compose64Int A B =
      (List.range' 0 64 1).foldl (fun o i =>
        (List.range' 0 64 1).foldl (fun o' k =>
          o'.push ((List.range' 1 63 1).foldl (fun best j =>
            let v := A.getD (i * 64 + j) 0 + B.getD (j * 64 + k) 0
            if v < best then v else best) (A.getD (i * 64) 0 + B.getD k 0))) o)
        (Array.emptyWithCapacity 4096) := by
  have hif (v best : Int) :
      (if v < best then (pure (ForInStep.yield v) : Id (ForInStep Int)) else pure (ForInStep.yield best)) =
        pure (ForInStep.yield (if v < best then v else best)) := by
    split_ifs <;> rfl
  unfold DiskCovering.N29.Lower.NativeKernel.FanQuotesFast.compose64Int
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_comp, hif, forIn_list_yield_eq,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, show (64 : Nat) - 1 = 63 by decide]
  exact forIn_list_yield_eq _ _ _

theorem compose64Int_eq (A B : Array Int) :
    fromFlat64 (DiskCovering.N29.Lower.NativeKernel.FanQuotesFast.compose64Int A B) =
      compose (fromFlat64 A) (fromFlat64 B) := by
  let g (i k : Nat) : Int :=
    (List.range' 1 63 1).foldl (fun best j =>
      let v := A.getD (i * 64 + j) 0 + B.getD (j * 64 + k) 0
      if v < best then v else best) (A.getD (i * 64) 0 + B.getD k 0)
  have hdef : DiskCovering.N29.Lower.NativeKernel.FanQuotesFast.compose64Int A B =
      (List.range' 0 64 1).foldl (fun o i =>
        (List.range' 0 64 1).foldl (fun o' k => o'.push (g i k)) o)
        (Array.emptyWithCapacity 4096) := compose64Int_unfold A B
  obtain ⟨_, _, hget⟩ := foldl_flat_push_spec (List.range' 0 64 1) (Array.emptyWithCapacity 4096) g
  apply Vector.ext; intro i hi; apply Vector.ext; intro k hk
  change value (fromFlat64 (DiskCovering.N29.Lower.NativeKernel.FanQuotesFast.compose64Int A B)) ⟨i, hi⟩ ⟨k, hk⟩ =
    value (compose (fromFlat64 A) (fromFlat64 B)) ⟨i, hi⟩ ⟨k, hk⟩
  rw [value_fromFlat64, hdef, compose_value]
  have heq : (Array.emptyWithCapacity 4096 : Array Int).size + i * 64 + k = i * 64 + k := by simp
  have hval := hget i k (by simpa [List.length_range'] using hi) hk
  rw [heq] at hval
  simp only [List.getElem_range', Nat.zero_add, Nat.one_mul] at hval
  rw [hval]
  let f (j : Fin 64) : Int := value (fromFlat64 A) ⟨i, hi⟩ j + value (fromFlat64 B) j ⟨k, hk⟩
  have hf (j : Nat) (hj : j < 64) :
      A.getD (i * 64 + j) 0 + B.getD (j * 64 + k) 0 = f ⟨j, hj⟩ := by
    simp only [f, value_fromFlat64]
  obtain ⟨h0, hmem, hlb⟩ := foldl_min_spec (List.range' 1 63 1) (A.getD (i * 64) 0 + B.getD k 0)
    (fun j => A.getD (i * 64 + j) 0 + B.getD (j * 64 + k) 0)
  apply le_antisymm
  · apply below_meet f
    intro j
    cases hv : j.val with
    | zero =>
      have : j = ⟨0, by decide⟩ := Fin.ext hv
      rw [this]
      rw [show f ⟨0, by decide⟩ = A.getD (i * 64) 0 + B.getD k 0 by simp [f, value_fromFlat64]]
      exact h0
    | succ j' =>
      have hjm : j.val ∈ List.range' 1 63 1 := by
        rw [List.mem_range']; exact ⟨j', by have := j.isLt; omega, by omega⟩
      have hle := hmem j.val hjm
      rwa [hf j.val j.isLt] at hle
  · apply hlb
    · simpa [f, value_fromFlat64] using meet_le f ⟨0, by decide⟩
    · intro j hj
      rw [List.mem_range'] at hj
      obtain ⟨j', hj', rfl⟩ := hj
      simp only [Nat.one_mul]
      rw [hf (1 + j') (by omega)]
      exact meet_le f ⟨1 + j', by omega⟩

private theorem charge64Int_unfold (A B : Array Int) :
    DiskCovering.N29.Lower.NativeKernel.FanQuotesFast.charge64Int A B =
      (List.range' 0 64 1).foldl (fun best i =>
        (List.range' 0 64 1).foldl (fun best' j =>
          let v := A.getD (i * 64 + j) 0 + B.getD (j * 64 + i) 0
          if v < best' then v else best') best) (A.getD 0 0 + B.getD 0 0) := by
  have hif (v best : Int) :
      (if v < best then (pure (ForInStep.yield v) : Id (ForInStep Int)) else pure (ForInStep.yield best)) =
        pure (ForInStep.yield (if v < best then v else best)) := by
    split_ifs <;> rfl
  unfold DiskCovering.N29.Lower.NativeKernel.FanQuotesFast.charge64Int
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_comp, hif, forIn_list_yield_eq,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  exact forIn_list_yield_eq _ _ _

theorem charge64Int_eq (A B : Array Int) :
    DiskCovering.N29.Lower.NativeKernel.FanQuotesFast.charge64Int A B =
      charge (fromFlat64 A) (fromFlat64 B) := by
  let f (i j : Fin 64) : Int := value (fromFlat64 A) i j + value (fromFlat64 B) j i
  let g (i : Nat) (b : Int) : Int :=
    (List.range' 0 64 1).foldl (fun best j =>
      let v := A.getD (i * 64 + j) 0 + B.getD (j * 64 + i) 0
      if v < best then v else best) b
  have hinner (i : Nat) (hi : i < 64) (b : Int) :
      g i b ≤ b ∧ (∀ j : Fin 64, g i b ≤ f ⟨i, hi⟩ j) ∧
      (∀ v, v ≤ b → (∀ j : Fin 64, v ≤ f ⟨i, hi⟩ j) → v ≤ g i b) := by
    obtain ⟨h0, hmem, hlb⟩ := foldl_min_spec (List.range' 0 64 1) b
      (fun j => A.getD (i * 64 + j) 0 + B.getD (j * 64 + i) 0)
    refine ⟨h0, ?_, ?_⟩
    · intro j
      have hjm : j.val ∈ List.range' 0 64 1 := by
        rw [List.mem_range']; exact ⟨j.val, j.isLt, by omega⟩
      have hle := hmem j.val hjm
      simpa only [f, value_fromFlat64] using hle
    · intro v hv hall
      apply hlb v hv
      intro j hj
      rw [List.mem_range'] at hj
      obtain ⟨j', hj', rfl⟩ := hj
      simp only [Nat.zero_add, Nat.one_mul]
      simpa only [f, value_fromFlat64] using hall ⟨j', by omega⟩
  have houter (g' : Nat → Int → Int)
      (hg : ∀ i (hi : i < 64) b, g' i b ≤ b ∧ (∀ j : Fin 64, g' i b ≤ f ⟨i, hi⟩ j) ∧
        (∀ v, v ≤ b → (∀ j : Fin 64, v ≤ f ⟨i, hi⟩ j) → v ≤ g' i b))
      (xs : List Nat) (hxs : ∀ i ∈ xs, i < 64) (init : Int) :
      xs.foldl (fun best i => g' i best) init ≤ init ∧
      (∀ i (hi : i ∈ xs) (j : Fin 64), xs.foldl (fun best i => g' i best) init ≤ f ⟨i, hxs i hi⟩ j) ∧
      (∀ v, v ≤ init → (∀ i (hi : i ∈ xs) (j : Fin 64), v ≤ f ⟨i, hxs i hi⟩ j) →
        v ≤ xs.foldl (fun best i => g' i best) init) := by
    induction xs generalizing init with
    | nil => exact ⟨le_refl _, by simp, fun _ h _ => h⟩
    | cons x xs ih =>
      have hx : x < 64 := hxs x List.mem_cons_self
      obtain ⟨hg0, hgj, hglb⟩ := hg x hx init
      obtain ⟨h1, h2, h3⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) (g' x init)
      refine ⟨Int.le_trans h1 hg0, ?_, ?_⟩
      · intro i hi j
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact Int.le_trans h1 (hgj j)
        · exact h2 i hi' j
      · intro v hv hall
        apply h3 v (hglb v hv (fun j => hall x List.mem_cons_self j))
        intro i hi j; exact hall i (List.mem_cons_of_mem _ hi) j
  rw [charge64Int_unfold]
  obtain ⟨_, hmem, hlb⟩ := houter g hinner (List.range' 0 64 1)
    (fun i hi => by rw [List.mem_range'] at hi; obtain ⟨k, hk, rfl⟩ := hi; omega)
    (A.getD 0 0 + B.getD 0 0)
  apply le_antisymm
  · apply below_meet _ _ fun i => below_meet _ _ fun j => ?_
    have him : i.val ∈ List.range' 0 64 1 := by
      rw [List.mem_range']; exact ⟨i.val, i.isLt, by omega⟩
    exact hmem i.val him j
  · apply hlb
    · have := (meet_le (fun i : Fin 64 => meet (fun j : Fin 64 => f i j)) ⟨0, by decide⟩).trans
        (meet_le (fun j : Fin 64 => f ⟨0, by decide⟩ j) ⟨0, by decide⟩)
      simpa only [charge, f, value_fromFlat64] using this
    · intro i hi j
      have hlt : i < 64 := by rw [List.mem_range'] at hi; obtain ⟨k, hk, rfl⟩ := hi; omega
      exact (meet_le (fun i' : Fin 64 => meet (fun j' : Fin 64 => f i' j')) ⟨i, hlt⟩).trans
        (meet_le (fun j' : Fin 64 => f ⟨i, hlt⟩ j') j)

structure Segment (seams:Bool) where
  start:Flags
  rest:Route
  flat:Array Int
  proof:fromFlat64 flat=accumulate (quoteFor seams start) (rest.map (quoteFor seams))
def Segment.seq {s:Bool} (p:Segment s):Route:=p.start::p.rest
def atom (s:Bool) (d:Nat):Segment s:=⟨undigit d,[],toFlat64 (quoteFor s (undigit d)),fromFlat64_toFlat64 _⟩
def join {s:Bool} (a b:Segment s):Segment s:=
  ⟨a.start,a.rest++b.seq,DiskCovering.N29.Lower.NativeKernel.FanQuotesFast.compose64Int a.flat b.flat,by
    rw [compose64Int_eq,a.proof,b.proof,product_append];simp only [Segment.seq,List.map_append,List.map_cons]⟩
abbrev Op:=Nat×Nat×Nat
def run (s:Bool) (ops:List Op):Array (Segment s):=
  (ops.foldl (fun (acc, atoms) x=>
    if x.1=0 then
      if x.2.1 < 16 then
        match atoms.getD x.2.1 none with
        | some seg => (acc.push seg, atoms)
        | none =>
          let seg := atom s x.2.1
          (acc.push seg, atoms.set! x.2.1 (some seg))
      else (acc.push (atom s x.2.1), atoms)
    else match acc[x.2.1]?,acc[x.2.2]? with
      | some a,some b=>(acc.push (join a b), atoms)
      | _,_=>(acc.push (atom s 2), atoms)) (#[], Array.replicate 16 none)).1
theorem join_charge {s:Bool} (a b:Segment s):charge (fromFlat64 a.flat) (fromFlat64 b.flat)=cost s (a.seq++b.seq):=by
  have form:charge (fromFlat64 a.flat) (fromFlat64 b.flat)=meet (fun i=>value (compose (fromFlat64 a.flat) (fromFlat64 b.flat)) i i):=by
    simp only [charge,compose_value]
  rw [form,a.proof,b.proof,product_append]
  simp only [cost,Segment.seq,List.cons_append,List.map_append,List.map_cons,lower]

structure Row where
  code:Nat
  left:Nat
  right:Nat
  bill:Int
  deriving Inhabited
def readOp:CompactStream.Reader Op:=fun c=>do
  let (tag,c)←CompactStream.readNat c;let (a,c)←CompactStream.readNat c;let (b,c)←CompactStream.readNat c
  return ((tag,a,b),c)
def readRow:CompactStream.Reader Row:=fun c=>do
  let (k,c)←CompactStream.readNat c;let (a,c)←CompactStream.readNat c;let (b,c)←CompactStream.readNat c
  let (v,c)←CompactStream.readInt c;return (⟨k,a,b,v⟩,c)
def valid {s:Bool} (table:Array (Segment s)) (r:Row):Bool:=
  match table[r.left]?,table[r.right]? with
  | some a,some b=>decide (a.seq++b.seq=unkey r.code) && (r.bill == DiskCovering.N29.Lower.NativeKernel.FanQuotesFast.charge64Int a.flat b.flat)
  | _,_=>false
theorem payment {s:Bool} (table:Array (Segment s)) (r:Row) (paid:valid table r=true):r.bill=cost s (unkey r.code):=by
  cases left:table[r.left]? with
  | none=>simp [valid,left] at paid
  | some a=>
    cases right:table[r.right]? with
    | none=>simp [valid,left,right] at paid
    | some b=>
      have hpair : (decide (a.seq++b.seq=unkey r.code) && (r.bill == DiskCovering.N29.Lower.NativeKernel.FanQuotesFast.charge64Int a.flat b.flat)) = true := by
        rw [valid, left, right] at paid
        exact paid
      obtain ⟨hseq, hbill⟩ := Bool.and_eq_true_iff.mp hpair
      have hbill_eq : r.bill = DiskCovering.N29.Lower.NativeKernel.FanQuotesFast.charge64Int a.flat b.flat :=
        beq_iff_eq.mp hbill
      exact hbill_eq.trans ((charge64Int_eq a.flat b.flat).trans ((join_charge a b).trans (congrArg (cost s) (of_decide_eq_true hseq))))

end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes
