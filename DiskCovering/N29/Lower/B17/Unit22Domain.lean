module

public import DiskCovering.Geometry.Rod.RodAngleCertificate

@[expose] public section

/-! Ear-relative owner words and physical rod-path semantics for the marked ten-shell disk.
Coordinates are lifted integers, so the first coordinate can be negative. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22
open Geometry.Basic (length vsub)

open Geometry.UnitDiskVoronoi

/-- All ten fan advances after cutting out the owner ear, in source lexicographic order. -/
def gapLists : Nat → Nat → List (List Nat)
  | 0, t => if t = 0 then [[]] else []
  | n+1, t => (List.range 4).flatMap fun a =>
      if a ≤ t ∧ t-a ≤ 3*n then (gapLists n (t-a)).map (a :: ·) else []

private theorem sum_bound (g : List Nat) (h : ∀ a ∈ g, a ≤ 3) :
    g.sum ≤ 3*g.length := by
  induction g with
  | nil => simp
  | cons a g ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons,List.length_cons]
    omega

theorem mem_gapLists (g : List Nat) (n t : Nat) :
    g ∈ gapLists n t ↔ g.length = n ∧ (∀ a ∈ g, a ≤ 3) ∧ g.sum = t := by
  induction n generalizing g t with
  | zero =>
    cases g <;> by_cases h : t = 0 <;> simp [gapLists,h,eq_comm] at *
  | succ n ih =>
    constructor
    · intro hg
      obtain ⟨a,ha,hg⟩ := List.mem_flatMap.mp hg
      simp only [List.mem_range] at ha
      split at hg
      next h =>
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hg
        obtain ⟨hlen,hcap,hs⟩ := (ih l (t-a)).mp hl
        refine ⟨by simp [hlen], ?_, by simp only [List.sum_cons,hs]; omega⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · omega
        · exact hcap k hk
      next => simp at hg
    · rintro ⟨hn,hcap,hs⟩
      cases g with
      | nil => simp at hn
      | cons a g =>
        have ha := hcap a (by simp)
        have ht (k : Nat) (hk : k ∈ g) := hcap k (by simp [hk])
        have hb := sum_bound g ht
        simp only [List.length_cons,Nat.succ.injEq] at hn
        simp only [List.sum_cons] at hs
        refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
        rw [ite_eq_left (show a ≤ t ∧ t-a ≤ 3*n by omega)]
        exact List.mem_map.mpr ⟨g,(ih g (t-a)).mpr ⟨hn,ht,by omega⟩,rfl⟩

def cumulative (start : Int) : List Nat → List Int
  | [] => [start]
  | a :: g => start :: cumulative (start + a) g

def earWord (g : List Nat) (offset : Nat) : List Int :=
  match g with
  | [] => []
  | a :: tail => cumulative (-(offset : Int)) ((a+1) :: tail)

def words : List (List Int) :=
  (gapLists 10 16).flatMap fun g =>
    (List.range (g.getD 0 0)).map (earWord g)

theorem mem_words (w : List Int) :
    w ∈ words ↔ ∃ g : List Nat, ∃ off : Nat, g.length = 10 ∧
      (∀ a ∈ g, a ≤ 3) ∧ g.sum = 16 ∧ off < g.getD 0 0 ∧ earWord g off = w := by
  constructor
  · intro h
    obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp h
    obtain ⟨off,ho,rfl⟩ := List.mem_map.mp h
    obtain ⟨hn,ha,hs⟩ := (mem_gapLists g 10 16).mp hg
    exact ⟨g,off,hn,ha,hs,List.mem_range.mp ho,rfl⟩
  · rintro ⟨g,off,hn,ha,hs,ho,rfl⟩
    exact List.mem_flatMap.mpr ⟨g,(mem_gapLists g 10 16).mpr ⟨hn,ha,hs⟩,
      List.mem_map.mpr ⟨off,List.mem_range.mpr ho,rfl⟩⟩

structure SparseRow where
  key : Nat
  lo : List Int
  hi : List Int
  scale : Nat
  weights : List Nat
  ownerPrice : Nat
  diagonal : List Int
deriving Inhabited

structure Price where
  start : Nat
  stop : Nat
  weight : Nat
  cost : Nat
deriving Inhabited

structure PaidWord where
  index : Nat
  word : List Int
  paths : Array Nat
deriving Inhabited

structure Packet where
  priceScale : Nat
  diagonal : List Int
  multipliers : List Nat
  rowKeys : List Nat
  priced : List Price
  cases : List PaidWord
deriving Inhabited

def tri (f a b c : Nat) := [(f,a),(f,b),(f,c)]

/-- The source ceil-division test places j in precisely the corresponding
half-open lifted interval of one full period, also across the negative cut. -/
theorem lift_test (c a b j : Int) (hca : c ≤ a) (hab : a ≤ b) (hbc : b ≤ c+17) :
    j+17*((a-j+16)/17) < b ↔
      a ≤ j+17*((c-j+16)/17) ∧ j+17*((c-j+16)/17) < b := by omega

theorem unique_shell (w : Nat → Int) (j : Int)
    (ordered : ∀ a b, a ≤ b → b ≤ 10 → w a ≤ w b) (cycle : w 10 = w 0 + 17) :
    ∃! s : Fin 10, j+17*((w s.val-j+16)/17) < w (s.val+1) := by
  let x := j+17*((w 0-j+16)/17)
  have h0 : w 0 ≤ x := by dsimp [x]; omega
  have h10 : x < w 10 := by rw [cycle]; dsimp [x]; omega
  let seen := (Finset.range 11).filter fun i => w i ≤ x
  have hz : 0 ∈ seen := Finset.mem_filter.mpr ⟨by decide,h0⟩
  let m := seen.max' ⟨0,hz⟩
  have hm : m ∈ seen := Finset.max'_mem _ _
  obtain ⟨hmr,hmw⟩ := Finset.mem_filter.mp hm
  have hm11 := Finset.mem_range.mp hmr
  have hmlt : m < 10 := by
    by_contra hn
    have he : m=10 := by omega
    rw [he] at hmw
    omega
  have later : x < w (m+1) := by
    by_contra hn
    have hmem : m+1 ∈ seen := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩
    have hle : m+1 ≤ m := Finset.le_max' seen _ hmem
    omega
  have coords (t : Fin 10) :
      j+17*((w t.val-j+16)/17) < w (t.val+1) ↔ w t.val ≤ x ∧ x < w (t.val+1) := by
    apply lift_test
    · exact ordered 0 t.val (by omega) (by omega)
    · exact ordered t.val (t.val+1) (by omega) (by omega)
    · rw [← cycle]
      exact ordered (t.val+1) 10 (by omega) (by omega)
  refine ⟨⟨m,hmlt⟩,(coords _).mpr ⟨hmw,later⟩,?_⟩
  intro s hs
  obtain ⟨hsl,hsr⟩ := (coords s).mp hs
  apply Fin.ext
  change s.val = m
  by_contra hn
  rcases lt_or_gt_of_ne hn with hsm | hms
  · have := ordered (s.val+1) m (by omega) (by omega)
    omega
  · have := ordered (m+1) s.val (by omega) (by omega)
    omega

/-- The 39 physical triangles carry center labels in the order of the original
29 centers: 17 owners, 10 shells, 2 deep sites. Ordinary outer triangles retain
the unique shell owning their lifted half-open interval. -/
def faceSites (faces : List (List Nat)) (w : List Int) : List (List Nat) :=
  let ordinary := (List.range 15).map fun k =>
    let j : Nat := k+2
    let shell := (List.range 10).find? fun t =>
      let cut := w.getD t 0
      let next := w.getD (t+1) 0
      decide ((j : Int) + 17 * ((cut - j + 16) / 17) < next)
    [17+shell.getD 85,j,(j+1)%17]
  let seams := (List.range 10).map fun t =>
    [17+t,17+(t+1)%10,((w.getD ((t+1)%10) 0)%17).toNat]
  [[0,1,2],[17,0,2]] ++ ordinary ++ seams ++ faces.map (List.map (17+·))

/-- Two owner legs for each boundary anchor, and three legs meeting at the
same face witness for each triangle. -/
def rods (faces : List (List Nat)) (w : List Int) : List (Nat × Nat) :=
  let anchors := (List.range 17).flatMap fun j => [(j,17+j),(j,17+(j+1)%17)]
  anchors ++ (faceSites faces w).zipIdx.flatMap fun f =>
    f.1.map fun v => (46+f.2,17+v)

noncomputable def assignment (q : Fin 17 → Point) (c : Fin 29 → Point) (f : Fin 39 → Point)
    (v : Nat) : Point :=
  if h : v < 17 then q ⟨v,h⟩
  else if k : v < 46 then c ⟨v-17,by omega⟩
  else if m : v < 85 then f ⟨v-46,by omega⟩ else (0,0)

/-- Transfer geometric contacts at the two adjacent owners and the common
face witnesses into all actual edges. This uses no independence assumption on
the 151 rods. -/
theorem rods_of_contacts {fs : List (List Nat)} {w : List Int} {p : Nat → Point} {r : ℝ}
    (anchorContact : ∀ j < 17,
      length (vsub (p j) (p (17+j))) ≤ r ∧ length (vsub (p j) (p (17+(j+1)%17))) ≤ r)
    (faceContact : ∀ i vertices, (faceSites fs w)[i]? = some vertices → ∀ v ∈ vertices,
      length (vsub (p (46+i)) (p (17+v))) ≤ r) :
    ∀ uv ∈ rods fs w, length (vsub (p uv.1) (p uv.2)) ≤ r := by
  intro uv hu
  rcases List.mem_append.mp hu with ha | hf
  · obtain ⟨j,hj,hj'⟩ := List.mem_flatMap.mp ha
    have h := anchorContact j (List.mem_range.mp hj)
    rcases List.mem_cons.mp hj' with rfl | hj'
    · exact h.1
    · have hlast := List.mem_singleton.mp hj'
      subst uv
      exact h.2
  · obtain ⟨⟨vertices,i⟩,hi,hit⟩ := List.mem_flatMap.mp hf
    obtain ⟨v,hv,same⟩ := List.mem_map.mp hit
    rw [← same]
    exact faceContact i vertices (List.mk_mem_zipIdx_iff_getElem?.mp hi) v hv

/-- Reconstruct the sparse source's original, uncompressed endpoint numbering
and the box-wide leg cap of each edge. Only the witness path pricing changes
when a donor is reused on a word outside its original rectangle. -/
def sparsePaths (faces : List (List Nat)) (row : SparseRow) : List (Nat × Nat × Nat) :=
  let unit (es : List (Nat × Nat)) := es.map fun e => (e.1,e.2,1)
  let anchors := (List.range 17).flatMap fun j => [(j,17+j),(j,17+(j+1)%17)]
  let seams := (List.range 10).flatMap fun t =>
    let k := (t+1)%10
    let l := row.lo.getD k 0
    let d := row.hi.getD k 0 - l
    let mid := ((l+d/2)%17).toNat
    [(63+t,34+t,1),(63+t,34+k,1)] ++
      (if d ≤ 4 then [(63+t,(if d%2 = 0 then 17+mid else mid),d.toNat+1)] else [])
  let central := faces.zipIdx.flatMap fun f => f.1.map fun v => (73+f.2,34+v)
  let ordinary : List (Nat × Nat × Nat) := (List.range 15).flatMap fun k =>
    let j : Nat := k+2
    let candidates := (List.range 10).filter fun t =>
      let l := row.lo.getD t 0
      let h := if t = 9 then row.hi.getD 0 0 + 17 else row.hi.getD (t+1) 0
      decide ((j : Int) + 17*((l-j+16)/17) < h)
    let starts := candidates.filter fun t => !(candidates.contains ((t+9)%10))
    match starts with
    | [t] =>
      let n := candidates.length
      if 1 ≤ n ∧ n ≤ 4 then
        let center := if n=1 then 34+t else if n=2 then 63+t
          else if n=3 then 34+(t+1)%10 else 63+(t+1)%10
        [(46+j,center,n),(46+j,17+j,1),(46+j,17+(j+1)%17,1)]
      else []
    | _ => []
  unit (anchors ++ tri 46 17 18 19 ++ tri 47 34 17 19) ++ seams ++ unit central ++ ordinary

/-- The sentinel 1 ends each base-128 path. The bound on its length is charged
to this path; a missing sentinel, extra digits or physical vertex ≥85 fail. -/
def decodePath : Nat → Nat → Option (List Nat)
  | 0, code => if code = 1 then some [] else none
  | n+1, code =>
    if code = 1 then some [] else if code%128 < 85 ∧ code ≥ 128 then
      (decodePath n (code/128)).map (code%128 :: ·)
    else none

def checkPath (edges : List (Nat × Nat)) (e : Price) (encoded : Nat) : Bool :=
  match decodePath (e.cost+1) encoded with
  | none => false
  | some path =>
    let steps := path.length-1
    decide (steps ≤ e.cost) && Geometry.Rod.RodAngleCertificate.pathCheck edges steps e.start e.stop path

/-- The same two-vertex path must reject a missing edge, a shorter paid
length, an out-of-range vertex and a truncated sentinel. -/
theorem path_rejection_controls :
    checkPath [(0,1)] ⟨0,1,1,1⟩ 16512 = true ∧
    checkPath [(0,2)] ⟨0,1,1,1⟩ 16512 = false ∧
    checkPath [(0,1)] ⟨0,1,1,0⟩ 16512 = false ∧
    decodePath 2 (16512+85) = none ∧ decodePath 2 2 = none := by decide +kernel

theorem checkPath_sound {edges : List (Nat × Nat)} {e : Price} {encoded : Nat}
    {p : Nat → Point} {r : ℝ} (hr : 0 ≤ r)
    (actual : ∀ uv ∈ edges, length (vsub (p uv.1) (p uv.2)) ≤ r)
    (checked : checkPath edges e encoded = true) :
    length (vsub (p e.start) (p e.stop)) ≤ (e.cost : ℝ)*r := by
  unfold checkPath at checked
  split at checked
  next => contradiction
  next path hpath =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
    exact (Geometry.Rod.RodAngleCertificate.path_sound hr actual checked.2).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast checked.1) hr)

/-- The two true deep sites in the comparison diagram can be interchanged.
The sum and upper-radius bounds are the geometric inputs of the deep block. -/
theorem deep_square_budget {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 3609/800 - 3) (hs : x+y ≤ 2) :
    x^2+y^2 ≤ (3609/800-3 : ℝ)^2+(5-3609/800 : ℝ)^2 := by
  by_cases h : y ≤ 1
  · nlinarith [mul_nonneg (sub_nonneg.mpr (le_trans hxy h)) (show 0 ≤ 1+x by linarith),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+y by linarith)]
  · have q : 0 ≤ (3609/800-3-y)*(3609/800-3+y-2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [q, mul_nonneg (show 0 ≤ 2-y-x by linarith) (show 0 ≤ 2-y+x by linarith)]

end DiskCovering.N29.Lower.B17.B17Unit22
