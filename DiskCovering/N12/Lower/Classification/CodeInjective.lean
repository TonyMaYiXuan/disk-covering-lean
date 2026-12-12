module

public import DiskCovering.N12.Lower.Classification.OrbitCheck

@[expose] public section

/-! The orbit serialization is injective on bounded face lists, up to face
order.  Equality of these integers is thus an equality of the actual finite
complexes; no hash collision or unproved data-decoding convention is used. -/

namespace DiskCovering.N12.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N12.Lower.Energy.Metric

def littleEndian (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: xs => a + base*littleEndian base xs

theorem littleEndian_append (base : ℕ) (xs ys : List ℕ) :
    littleEndian base (xs++ys) =
      littleEndian base xs + base^xs.length*littleEndian base ys := by
  induction xs with
  | nil => simp [littleEndian]
  | cons a xs ih =>
    simp only [List.cons_append,littleEndian,List.length_cons,ih,pow_succ]
    ring

theorem foldCode_eq (base acc : ℕ) (xs : List ℕ) :
    xs.foldl (fun a b => a*base+b) acc =
      acc*base^xs.length+littleEndian base xs.reverse := by
  induction xs generalizing acc with
  | nil => simp [littleEndian]
  | cons a xs ih =>
    simp only [List.foldl_cons,ih,List.length_cons,List.reverse_cons,
      littleEndian_append,List.length_reverse,littleEndian,pow_succ]
    ring

theorem littleEndian_injective {base : ℕ} (hbase : 0 < base)
    {xs ys : List ℕ} (hlen : xs.length = ys.length)
    (hx : ∀ a ∈ xs, a < base) (hy : ∀ a ∈ ys, a < base)
    (he : littleEndian base xs = littleEndian base ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    have hy0 : ys.length = 0 := by simpa using hlen.symm
    exact (List.length_eq_zero_iff.mp hy0).symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      have ha := hx a List.mem_cons_self
      have hb := hy b List.mem_cons_self
      have hab : a = b := by
        have hm := congrArg (fun n : ℕ => n % base) he
        simpa [littleEndian,Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt ha,
          Nat.mod_eq_of_lt hb] using hm
      subst b
      have hmul : base*littleEndian base xs = base*littleEndian base ys :=
        Nat.add_left_cancel he
      have htail := mul_left_cancel₀ (Nat.ne_of_gt hbase) hmul
      have htlen : xs.length = ys.length := by simpa using hlen
      have ht := ih htlen (fun x hh => hx x (List.mem_cons_of_mem _ hh))
        (fun y hh => hy y (List.mem_cons_of_mem _ hh)) htail
      exact congrArg (List.cons a) ht

private theorem digit_div {base q d : ℕ} (hb : 0 < base) (hd : d < base) :
    (q*base+d)/base = q := by
  apply (Nat.div_eq_iff hb).2
  constructor <;> omega

private theorem digit_mod {base q d : ℕ} (hd : d < base) :
    (q*base+d)%base = d := by
  simp [Nat.add_mod,Nat.mod_eq_of_lt hd]

def decodeFace (N code : ℕ) : Face :=
  ⟨(code/N)/N,(code/N)%N,code%N⟩

theorem decodeFace_faceCode {N : ℕ} (hN : 0 < N) (f : Face)
    (hf : f.a < N ∧ f.b < N ∧ f.c < N) :
    decodeFace N (faceCode N f) = f := by
  have hdiv : faceCode N f/N = f.a*N+f.b := digit_div hN hf.2.2
  have ha : (faceCode N f/N)/N = f.a := by
    rw [hdiv]
    exact digit_div hN hf.2.1
  have hb : (faceCode N f/N)%N = f.b := by
    rw [hdiv]
    exact digit_mod hf.2.1
  have hc : faceCode N f%N = f.c := digit_mod hf.2.2
  cases f
  simp_all [decodeFace]

theorem faceCode_lt {N : ℕ} (f : Face)
    (hf : f.a < N ∧ f.b < N ∧ f.c < N) : faceCode N f < N^3 := by
  have h1 := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hf.1)
  have hp : f.a*N+f.b < N*N := by nlinarith [hf.2.1]
  have h2 := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hp)
  dsimp [faceCode]
  nlinarith [hf.2.2]

theorem decode_map_faces {N : ℕ} (hN : 0 < N) (fs : List Face)
    (hf : ∀ f ∈ fs, f.a < N ∧ f.b < N ∧ f.c < N) :
    (fs.map (faceCode N)).map (decodeFace N) = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons,List.map_cons,decodeFace_faceCode hN f
      (hf f List.mem_cons_self),ih]
    exact fun g hg => hf g (List.mem_cons_of_mem _ hg)

theorem stateCode_eq_implies_perm {B I : ℕ} {fs gs : List Face}
    (hN : 0 < B+I) (hlen : fs.length = gs.length)
    (hf : ∀ f ∈ fs, f.a < f.b ∧ f.b < f.c ∧ f.c < B+I)
    (hg : ∀ f ∈ gs, f.a < f.b ∧ f.b < f.c ∧ f.c < B+I)
    (he : stateCode B I fs = stateCode B I gs) : fs.Perm gs := by
  let N := B+I
  let base := N^3
  let cmp : ℕ → ℕ → Bool := fun a b => decide (a ≤ b)
  let xs := (fs.map (faceCode N)).mergeSort cmp
  let ys := (gs.map (faceCode N)).mergeSort cmp
  have hf' (f : Face) (h : f ∈ fs) : f.a < N ∧ f.b < N ∧ f.c < N := by
    obtain ⟨hab,hbc,hc⟩ := hf f h
    exact ⟨hab.trans (hbc.trans hc),hbc.trans hc,hc⟩
  have hg' (f : Face) (h : f ∈ gs) : f.a < N ∧ f.b < N ∧ f.c < N := by
    obtain ⟨hab,hbc,hc⟩ := hg f h
    exact ⟨hab.trans (hbc.trans hc),hbc.trans hc,hc⟩
  have hx (d : ℕ) (hd : d ∈ xs.reverse) : d < base := by
    have hm : d ∈ fs.map (faceCode N) :=
      List.mem_mergeSort.mp (List.mem_reverse.mp hd)
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
    exact faceCode_lt f (hf' f hf)
  have hy (d : ℕ) (hd : d ∈ ys.reverse) : d < base := by
    have hm : d ∈ gs.map (faceCode N) :=
      List.mem_mergeSort.mp (List.mem_reverse.mp hd)
    obtain ⟨f,hg,rfl⟩ := List.mem_map.mp hm
    exact faceCode_lt f (hg' f hg)
  have hc : littleEndian base xs.reverse = littleEndian base ys.reverse := by
    change xs.foldl (fun a b => a*base+b) 0 =
      ys.foldl (fun a b => a*base+b) 0 at he
    simpa only [foldCode_eq,zero_mul,zero_add] using he
  have hl : xs.reverse.length = ys.reverse.length := by
    simp [xs,ys,hlen]
  have hbase : 0 < base := pow_pos hN 3
  have hrev := littleEndian_injective hbase hl hx hy hc
  have hxy : xs = ys := by simpa using congrArg List.reverse hrev
  have hp : (fs.map (faceCode N)).Perm (gs.map (faceCode N)) :=
    ((List.mergeSort_perm _ cmp).symm.trans (List.Perm.of_eq hxy)).trans
      (List.mergeSort_perm _ cmp)
  have hd := hp.map (decodeFace N)
  rw [decode_map_faces hN fs hf',decode_map_faces hN gs hg'] at hd
  exact hd

end DiskCovering.N12.Lower.Classification
