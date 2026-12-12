module

public import DiskCovering.N30.Lower.B18.K10.Separator.Scan
public import DiskCovering.N30.Lower.B18.K10.Marked.Mesh

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorFast
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortSeparator B16.StarFaceGeometry B16.TwoFiveStars
open Classification.ShortCaps (arcTurn arcCross path_injOn)
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarBudget
open DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorSides
open DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorFlood
open DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorOriginal
open DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorBank (lines)
open DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorCell (areaMax fee u rate count)
open DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain (tick)
open scoped Classical BigOperators

/-- Directed shell cycle arc from `shell s₀` forward `L` steps. -/
def shellArc (s₀ : Fin 10) (L : Nat) : Finset Edge :=
  (Finset.range L).image fun t => (shell (s₀ + Fin.ofNat 10 t), shell (s₀ + (Fin.ofNat 10 (t + 1))))

/-- Inner rods of a 3-rod or 4-rod separator (excluding the two outer rim-to-shell rods). -/
def innerRods : (path : Route) → Fin (path.n - 2) → Edge
  | .three p s => ![(p, s)]
  | .four p s t => ![(p, s), (s, t)]

/-- Check a central-patch half decomposition along `shellArc s₀ L ∪ innerRods`. -/
def checkCore (C : Finset (Finset Site)) (s₀ : Fin 10) (L : Nat) {k : Nat}
    (rods : Fin k → Edge) (fs : Finset Tri) (pay : Fin k → Tri) : Bool :=
  let on := Finset.univ.image rods
  let sa := shellArc s₀ L
  fs.checkAll (fun f => proper f && decide (labels f ∈ C ∧ useCount pay f ≤ 2)) &&
    fs.checkAll (fun f => fs.checkAll (fun g => (boundary f).checkAll fun e =>
      decide (e ∈ boundary g → f = g))) &&
    (List.finRange k).all (fun i => let e := rods i; let f := pay i
      decide (f ∈ fs ∧ e.1 ≠ e.2 ∧ e.1 ∈ labels f ∧ e.2 ∈ labels f)) &&
    decide (boundaryEdges fs boundary = sa ∪ on ∧ Disjoint sa on ∧ Function.Injective rods)

/-- Compute candidate central-patch half for a route and its barrier edges. -/
def coreCandidates (C : Finset (Finset Site)) (vC : Adj) (s₀ : Fin 10) (L : Nat) (path : Route) :
    Option Nat :=
  let k := path.n - 2
  let rs := innerRods path
  let first : Edge := match path with | .three p s => (p, s) | .four p s _ => (p, s)
  let locked := Finset.univ.image rs
  let cands := (neighbors vC first.1 first.2).map fun z =>
    let t := around first.1 first.2 z
    let fs := grow vC locked 40 [t] ∅
    let pay : Fin k → Tri := fun j =>
      let e := rs j
      let opts := (neighbors vC e.1 e.2).map (around e.1 e.2)
      (opts.find? (fun f => decide (f ∈ fs))).getD t
    (fs, pay)
  (cands.find? fun (fs, pay) => checkCore C s₀ L rs fs pay).map fun (fs, _) => fs.card

/-- 18-bit mask of forbidden `m ∈ 1..17` for a certified central split `(c1, c2)`. -/
def forbiddenMask (n diff c1 c2 : Nat) : Nat :=
  (List.range 17).foldl (fun mask j =>
    let m := j + 1
    let fj : Fin 17 := Fin.ofNat 17 j
    let f1 := c1 + (10 - diff) + (18 - m)
    let f2 := c2 + diff + m
    if within n fj f1 && within n (TenSeparatorScan.opposite fj) f2 then
      mask ||| (1 <<< m)
    else mask) 0

structure FastRule where
  a : Nat
  b : Nat
  mask : Nat
  deriving DecidableEq

/-- Precompute all certified central-patch separator bitmask rules for `C` in ~10 ms. -/
def fastRules (C : Finset (Finset Site)) : List FastRule :=
  let vC := joins C
  (List.finRange 10).flatMap fun a => (List.finRange 10).flatMap fun b =>
    if a.val < b.val then
      let x := shell a
      let y := shell b
      let diff := b.val - a.val
      let single := if (neighbors vC x y).isEmpty then [] else [Route.three x y]
      let double := (TenSeparatorScan.interiors.filter (fun p =>
        !(neighbors vC x p).isEmpty && !(neighbors vC p y).isEmpty)).map (fun p => Route.four x p y)
      (single ++ double).filterMap fun path =>
        match coreCandidates C vC b (10 - diff) path, coreCandidates C vC a diff path.rev with
        | some c1, some c2 =>
          let mask := forbiddenMask path.n diff c1 c2
          if mask == 0 then none else some ⟨a.val, b.val, mask⟩
        | _, _ => none
    else []

/-- O(1) prefix-sum lookup for a list of `FastRule`s against a full word `w`. -/
def hitsFast (w : Word) (rules : List FastRule) : Bool :=
  let prefs : Array Nat := Array.ofFn fun i : Fin 11 => «prefix» w i.val
  rules.any fun r =>
    let m1 := prefs.getD r.b 0 - prefs.getD (r.a + 1) 0
    let m2 := prefs.getD (r.b + 1) 0 - prefs.getD r.a 0
    r.mask.testBit m1 || r.mask.testBit m2

/-- Running cyclic rim offset starting from `«prefix» w s₀.val` through `t` shells. -/
def cyclicPrefix (w : Word) (s₀ : Fin 10) (t : Nat) : Nat :=
  «prefix» w s₀.val + ∑ r ∈ Finset.range t, steps w (s₀ + Fin.ofNat 10 r)

/-- First and last endpoints of a `Route`. -/
def routeFirst : Route → Site
  | .three p _ => p
  | .four p _ _ => p

def routeLast : Route → Site
  | .three _ s => s
  | .four _ _ t => t

private theorem own_add_18 (x : Nat) : own (x + 18) = own x := by
  simp only [own]; congr 1; apply Fin.ext; simp [Fin.ofNat]

private theorem prefix_ten (w : Word) (total : ∑ i : Fin 10, steps w i = 18) : «prefix» w 10 = 18 := by
  change ∑ k ∈ Finset.range 10, steps w (Fin.ofNat 10 k) = 18
  rw [← Fin.sum_univ_eq_sum_range (fun k : Nat => steps w (Fin.ofNat 10 k))]
  have hc (k : Fin 10) : Fin.ofNat 10 k.val = k := by apply Fin.ext; simp [Fin.ofNat]
  simp_rw [hc]; exact total

private theorem prefix_add_split (w : Word) (a b : Nat) :
    «prefix» w (a + b) = «prefix» w a + ∑ r ∈ Finset.range b, steps w (Fin.ofNat 10 (a + r)) := by
  unfold «prefix»
  exact Finset.sum_range_add (fun k => steps w (Fin.ofNat 10 k)) a b

private theorem cyclicPrefix_add_split (w : Word) (s₀ : Fin 10) (t : Nat) :
    cyclicPrefix w s₀ t = «prefix» w (s₀.val + t) := by
  unfold cyclicPrefix
  rw [prefix_add_split]
  congr 1
  apply Finset.sum_congr rfl; intro r _
  congr 1; apply Fin.ext; simp [Fin.val_add, Fin.ofNat, Nat.add_mod]

private theorem cyclicPrefix_own (w : Word) (total : ∑ i : Fin 10, steps w i = 18)
    (s₀ : Fin 10) (t : Nat) (ht : t ≤ 10) :
    own (cyclicPrefix w s₀ t) = own («prefix» w (s₀ + Fin.ofNat 10 t).val) := by
  have hsum : cyclicPrefix w s₀ t = «prefix» w (s₀.val + t) := cyclicPrefix_add_split w s₀ t
  rw [hsum]
  by_cases hlt : s₀.val + t < 10
  · have hv : (s₀ + Fin.ofNat 10 t).val = s₀.val + t := by
      simp [Fin.val_add, Fin.ofNat, Nat.mod_eq_of_lt hlt]
    rw [hv]
  · have hge : 10 ≤ s₀.val + t := Nat.not_lt.mp hlt
    have hlt2 : s₀.val + t - 10 < 10 := by omega
    have hv : (s₀ + Fin.ofNat 10 t).val = s₀.val + t - 10 := by
      have : (s₀.val + t) % 10 = s₀.val + t - 10 := by omega
      simpa [Fin.val_add, Fin.ofNat, Nat.add_mod] using this
    rw [hv]
    have hsplit : s₀.val + t = 10 + (s₀.val + t - 10) := by omega
    have h10 : «prefix» w 10 = 18 := prefix_ten w total
    have hmod : ∀ r : Nat, Fin.ofNat 10 (10 + r) = Fin.ofNat 10 r := fun r => by
      apply Fin.ext; simp [Fin.ofNat]
    conv_lhs => rw [hsplit]
    rw [prefix_add_split, h10]
    simp_rw [hmod]
    change own (18 + «prefix» w (s₀.val + t - 10)) = _
    rw [Nat.add_comm, own_add_18]

private theorem cyclicPrefix_succ (w : Word) (s₀ : Fin 10) (t : Nat) :
    cyclicPrefix w s₀ (t + 1) = cyclicPrefix w s₀ t + steps w (s₀ + Fin.ofNat 10 t) := by
  simp only [cyclicPrefix, Finset.sum_range_succ, Nat.add_assoc]

private theorem cyclicPrefix_10 (w : Word) (total : ∑ i : Fin 10, steps w i = 18) (s₀ : Fin 10) :
    cyclicPrefix w s₀ 10 = «prefix» w s₀.val + 18 := by
  unfold cyclicPrefix
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun r => steps w (s₀ + Fin.ofNat 10 r))]
  have hc (k : Fin 10) : s₀ + Fin.ofNat 10 k.val = (Equiv.addLeft s₀) k := by
    change s₀ + Fin.ofNat 10 k.val = s₀ + k
    congr 1; apply Fin.ext; simp [Fin.ofNat]
  simp_rw [hc]
  rw [Equiv.sum_comp (Equiv.addLeft s₀) (fun i => steps w i)]
  exact total

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M)
variable (hb : M.diagram.B = 18) (hm : M.diagram.m = 30)
variable (C : Finset (Finset Site)) (actual : C = Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
local notation "D" => M.diagram
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "z" => fun j : Site => M.diagram.center (I j)
local notation "W" => originalWord M T.P T.ten T.whole
local notation "J" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt M T.P
local notation "S" => region C W
local notation "U" => upperRadius

private theorem value_swap (e : Edge) : value M T hb e.swap = -value M T hb e := by
  dsimp only [value, cross, Prod.swap]; ring

private theorem value_rev (a b : Site) : value M T hb (b, a) = -value M T hb (a, b) :=
  value_swap M T hb (a, b)

private theorem boundary_sum (t : Tri) (hp : proper t = true) :
    (∑ e ∈ boundary t, value M T hb e) =
      value M T hb (t.1, t.2.1) + value M T hb (t.2.1, t.2.2) + value M T hb (t.2.2, t.1) := by
  obtain ⟨ab, ac, bc⟩ := of_decide_eq_true hp
  have h1 : (t.1, t.2.1) ∉ ({(t.2.1, t.2.2), (t.2.2, t.1)} : Finset Edge) := by
    intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨e, _⟩ | ⟨e, _⟩; exact ab e; exact ac e
  have h2 : (t.2.1, t.2.2) ∉ ({(t.2.2, t.1)} : Finset Edge) := by
    intro h; simp only [Finset.mem_singleton, Prod.mk.injEq] at h; exact bc h.1
  simp only [boundary, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  ring

private def triFee (t : Tri) : ℝ :=
  M.diagram.rho ^ 2 * tax M.diagram.rho (faceAt M T hb hm C actual t) / 2

private theorem triFee_nonneg (t : Tri) : 0 ≤ triFee M T hb hm C actual t :=
  div_nonneg (mul_nonneg (sq_nonneg _) (tax_nonneg M.diagram.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) _)) (by norm_num)

include hm actual in
private theorem tri_max (t : Tri) (hp : proper t = true) (hmem : labels t ∈ S) :
    value M T hb (t.1, t.2.1) + value M T hb (t.2.1, t.2.2) + value M T hb (t.2.2, t.1) +
      2 * triFee M T hb hm C actual t ≤ M.diagram.rho ^ 2 * maximumArea := by
  have hfa := face_area M T hb hm C actual t hp hmem
  rw [boundary_sum M T hb t hp] at hfa
  have hdist : M.diagram.rho ^ 2 * area (faceAt M T hb hm C actual t) M.diagram.rho +
      2 * triFee M T hb hm C actual t = M.diagram.rho ^ 2 * maximumArea := by
    unfold triFee tax; ring
  linarith only [hfa, hdist]

include hm actual in
private theorem rod_half_edge (t : Tri) (hmem : labels t ∈ S) {a b : Site}
    (hne : a ≠ b) (ha : a ∈ labels t) (hb' : b ∈ labels t) (u₀ gain : ℚ)
    (pos : 0 < u₀) (cap : 1 / 2 + (1 / 4) * u₀ / (4 + u₀) + gain ≤ 1299038 / 2000000) :
    energy M T hb (a, b) / (4 * (u₀ : ℝ)) - triFee M T hb hm C actual t ≤
      (1 / (u₀ : ℝ) - (gain : ℝ)) * M.diagram.rho ^ 2 := by
  have emb := Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have id := faceAt_eq M T hb hm C actual t hmem
  exact DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.half_edge D _
    (fun h => hne (emb h)) (id.symm ▸ Finset.mem_image_of_mem I ha)
    (id.symm ▸ Finset.mem_image_of_mem I hb') u₀ gain pos cap

include hm actual in
private theorem rod_length_le (t : Tri) (hmem : labels t ∈ S) {a b : Site}
    (hne : a ≠ b) (ha : a ∈ labels t) (hb' : b ∈ labels t) :
    length (vsub (z a) (z b)) ≤ 2 * U := by
  have emb := Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have face := faceAt_eq M T hb hm C actual t hmem
  obtain ⟨_, _, l, r⟩ := Classification.ShortCaps.original_pair D (fun eq => hne (emb eq))
    (face.symm ▸ Finset.mem_image_of_mem I ha) (face.symm ▸ Finset.mem_image_of_mem I hb')
  have bound := Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk
    M.diagram.radius_nonneg (cell_distance_le M.diagram.covering l) (cell_distance_le M.diagram.covering r)
  dsimp only [Energy.SupportCapacity.SupportCapacityGeometry.edgeLength] at bound
  linarith only [bound, M.diagram.rho_lt.trans radius_lt_upperRadius]

include hm actual in
private theorem core_account (s₀ : Fin 10) (L : Nat) (hL : L ≤ 10) {k : Nat}
    (rods : Fin k → Edge) (fs : Finset Tri) (pay : Fin k → Tri)
    (ok : checkCore C s₀ L rods fs pay = true) :
    (∀ i : Fin k, length (vsub (z (rods i).1) (z (rods i).2)) ≤ 2 * U) ∧
    (∀ (u₀ gain : ℚ), 0 < u₀ → 1 / 2 + (1 / 4) * u₀ / (4 + u₀) + gain ≤ 1299038 / 2000000 →
      (∑ t ∈ Finset.range L, value M T hb (shell (s₀ + Fin.ofNat 10 t), shell (s₀ + (Fin.ofNat 10 (t + 1))))) +
        (∑ i : Fin k, value M T hb (rods i)) + (∑ i : Fin k, energy M T hb (rods i)) / (4 * (u₀ : ℝ)) ≤
        (fs.card : ℝ) * (M.diagram.rho ^ 2 * maximumArea) + (k : ℝ) * ((1 / (u₀ : ℝ) - (gain : ℝ)) * M.diagram.rho ^ 2)) := by
  simp only [checkCore, Bool.and_eq_true, Finset.checkAll_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨good, unique⟩, rod⟩, bd, apart, inj⟩ := ok
  have hsub : ∀ t ∈ fs, labels t ∈ S := fun t ht => Finset.mem_union_left _ (good t ht).2.1
  constructor
  · intro i
    obtain ⟨hmf, hne, ha, hb'⟩ := rod i
    exact rod_length_le M T hb hm C actual (pay i) (hsub _ hmf) hne ha hb'
  · intro u₀ gain pos cap
    have fee0 : ∀ t, 0 ≤ triFee M T hb hm C actual t := triFee_nonneg M T hb hm C actual
    have fibers := Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := fs) (g := pay)
      (fun i _ => (rod i).1) (triFee M T hb hm C actual)
    have price : (∑ i : Fin k, triFee M T hb hm C actual (pay i)) ≤ ∑ t ∈ fs, 2 * triFee M T hb hm C actual t := by
      rw [← fibers]
      apply Finset.sum_le_sum; intro t ht
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (good t ht).2.2) (fee0 t)
    have flow := sum_faces_eq_boundary fs boundary (value M T hb)
      (fun f hf g hg e he => unique f hf g hg e he) (fun e _ => by rw [value_swap M T hb e]; ring)
    rw [bd, Finset.sum_union apart, Finset.sum_image inj.injOn] at flow
    have hsa_inj : Set.InjOn (fun t : Nat => (shell (s₀ + Fin.ofNat 10 t), shell (s₀ + (Fin.ofNat 10 (t + 1)))))
        (Finset.range L) := by
      intro a ha b hb' eq
      have ha' := Finset.mem_range.mp ha; have hb'' := Finset.mem_range.mp hb'
      have h1 := Sum.inl.inj (Sum.inr.inj (congrArg Prod.fst eq))
      have h2 : Fin.ofNat 10 a = Fin.ofNat 10 b := add_left_cancel h1
      have h3 := congrArg Fin.val h2
      simp only [Fin.ofNat, Nat.mod_eq_of_lt (by omega : a < 10),
        Nat.mod_eq_of_lt (by omega : b < 10)] at h3
      exact h3
    rw [shellArc, Finset.sum_image hsa_inj] at flow
    have hcap := Finset.sum_le_sum (s := fs) (fun t ht => face_area M T hb hm C actual t (good t ht).1 (hsub t ht))
    have hdist : (∑ t ∈ fs, M.diagram.rho ^ 2 * area (faceAt M T hb hm C actual t) M.diagram.rho) +
        (∑ t ∈ fs, 2 * triFee M T hb hm C actual t) = (fs.card : ℝ) * (M.diagram.rho ^ 2 * maximumArea) := by
      rw [← Finset.sum_add_distrib]
      simp only [triFee, tax, show ∀ x : ℝ, M.diagram.rho ^ 2 * x + 2 * (M.diagram.rho ^ 2 * (maximumArea - x) / 2) =
        M.diagram.rho ^ 2 * maximumArea from fun x => by ring, Finset.sum_const, nsmul_eq_mul]
    have hedge : ∀ i : Fin k, energy M T hb (rods i) / (4 * (u₀ : ℝ)) - triFee M T hb hm C actual (pay i) ≤
        (1 / (u₀ : ℝ) - (gain : ℝ)) * M.diagram.rho ^ 2 := fun i => by
      obtain ⟨hmf, hne, ha, hb'⟩ := rod i
      exact rod_half_edge M T hb hm C actual (pay i) (hsub _ hmf) hne ha hb' u₀ gain pos cap
    have hall := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => hedge i)
    rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hall
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hall
    change (∑ t ∈ fs, ∑ e ∈ boundary t, value M T hb e) ≤ _ at hcap
    rw [flow] at hcap
    linarith only [hcap, price, hdist, hall]

private theorem own_ne_step (q d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) : own q ≠ own (q + d) := by
  intro h
  have hv := congrArg Fin.val (Sum.inl.inj h)
  simp only [Fin.ofNat] at hv
  omega

private theorem shell_ne_own (i : Fin 10) (q : Nat) : shell i ≠ own q := by
  intro h; cases h

private theorem own_ne_shell (q : Nat) (i : Fin 10) : own q ≠ shell i := by
  intro h; cases h

private theorem shell_ne_succ (i : Fin 10) : shell i ≠ shell (i + 1) := by
  intro h
  have h1 := Sum.inl.inj (Sum.inr.inj h)
  have h2 := congrArg Fin.val h1
  fin_cases i <;> simp at h2

private theorem port_mem_S (i : Fin 10) (j : Fin ((W).width i)) :
    let q := «prefix» W i.val + offset W i j.val
    ((W).skip i j = false → singleRow i q ∈ S) ∧
    ((W).skip i j = true → skippedRow i q ∈ S ∧ earRow q ∈ S) := by
  intro q
  have hent : entryRows W i j ⊆ S := fun t ht =>
    Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ht⟩⟩))
  constructor
  · intro hf; apply hent; simp [entryRows, hf, q]
  · intro ht; constructor <;> (apply hent; simp [entryRows, ht, q])

private theorem bridge_mem_S (i : Fin 10) : rimRow W i ∈ S :=
  Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

include hm actual in
private theorem port_ineq (i : Fin 10) (j : Fin ((W).width i)) :
    let q := «prefix» W i.val + offset W i j.val
    let c := cost W i j.val
    let tf : Tri := (shell i, own q, own (q + c))
    labels tf ∈ S ∧
    value M T hb (shell i, own q) +
      (∑ r ∈ Finset.range c, value M T hb (own (q + r), own (q + r + 1))) +
      value M T hb (own (q + c), shell i) + 2 * triFee M T hb hm C actual tf ≤
      (c : ℝ) * (M.diagram.rho ^ 2 * maximumArea) := by
  intro q c tf
  have hpm := port_mem_S M T C i j
  cases hsk : (W).skip i j with
  | false =>
    have hc : c = 1 := by simp [c, cost, j.isLt, hsk]
    have hlab : labels tf = singleRow i q := by simp [tf, labels, singleRow, hc]
    have hmem : labels tf ∈ S := hlab ▸ hpm.1 hsk
    have hp : proper tf = true := decide_eq_true ⟨shell_ne_own i q, shell_ne_own i (q + c), own_ne_step q c (by omega) (by omega)⟩
    have htm := tri_max M T hb hm C actual tf hp hmem
    refine ⟨hmem, ?_⟩
    simp only [hc, Finset.sum_range_one, Nat.add_zero, Nat.cast_one, one_mul]
    simpa [tf, hc] using htm
  | true =>
    have hc : c = 2 := by simp [c, cost, j.isLt, hsk]
    have hlab1 : labels tf = skippedRow i q := by simp [tf, labels, skippedRow, hc]
    have hmem1 : labels tf ∈ S := hlab1 ▸ (hpm.2 hsk).1
    have hp1 : proper tf = true := decide_eq_true ⟨shell_ne_own i q, shell_ne_own i (q + c), own_ne_step q c (by omega) (by omega)⟩
    have htm1 := tri_max M T hb hm C actual tf hp1 hmem1
    let te : Tri := (own q, own (q + 1), own (q + 2))
    have hlab2 : labels te = earRow q := by simp [te, labels, earRow]
    have hmem2 : labels te ∈ S := hlab2 ▸ (hpm.2 hsk).2
    have hp2 : proper te = true := decide_eq_true
      ⟨own_ne_step q 1 (by omega) (by omega), own_ne_step q 2 (by omega) (by omega),
        by simpa [Nat.add_assoc] using own_ne_step (q + 1) 1 (by omega) (by omega)⟩
    have htm2 := tri_max M T hb hm C actual te hp2 hmem2
    have hfee2 : 0 ≤ triFee M T hb hm C actual te := triFee_nonneg M T hb hm C actual te
    have hrev : value M T hb (own (q + 2), own q) = -value M T hb (own q, own (q + 2)) := value_rev M T hb _ _
    refine ⟨hmem1, ?_⟩
    simp only [hc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, Nat.cast_ofNat]
    have hq2 : q + 1 + 1 = q + 2 := by omega
    rw [hq2]
    dsimp only [tf, te] at htm1 htm2 ⊢
    rw [hc] at htm1 ⊢
    linarith only [htm1, htm2, hfee2, hrev]

include hm actual in
private theorem fan_ineq (i : Fin 10) :
    ∀ k ≤ (W).width i,
      let q₀ := «prefix» W i.val
      let s := offset W i k
      (s = 0 → value M T hb (shell i, own q₀) + (∑ r ∈ Finset.range s, value M T hb (own (q₀ + r), own (q₀ + r + 1))) +
        value M T hb (own (q₀ + s), shell i) = 0) ∧
      (0 < s → ∃ f₁ f₂ : Tri,
        labels f₁ ∈ S ∧ shell i ∈ labels f₁ ∧ own q₀ ∈ labels f₁ ∧
        labels f₂ ∈ S ∧ shell i ∈ labels f₂ ∧ own (q₀ + s) ∈ labels f₂ ∧
        value M T hb (shell i, own q₀) +
          (∑ r ∈ Finset.range s, value M T hb (own (q₀ + r), own (q₀ + r + 1))) +
          value M T hb (own (q₀ + s), shell i) +
          triFee M T hb hm C actual f₁ + triFee M T hb hm C actual f₂ ≤
          (s : ℝ) * (M.diagram.rho ^ 2 * maximumArea)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [offset, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
    refine ⟨fun _ => by rw [value_rev M T hb]; ring, fun h => by omega⟩
  | succ k ih =>
    intro hk
    have hlt : k < (W).width i := by omega
    have hstep : offset W i (k + 1) = offset W i k + cost W i k := by
      simp only [offset, Finset.sum_range_succ]
    have hcpos : 0 < cost W i k := by
      unfold cost; rw [dite_eq_left hlt]; split_ifs <;> omega
    have hspos : 0 < offset W i (k + 1) := by omega
    have ⟨hmtf, hpi⟩ := port_ineq M T hb hm C actual i ⟨k, hlt⟩
    set q₀ := «prefix» W i.val
    set s₀ := offset W i k
    set c := cost W i k
    set tf : Tri := (shell i, own (q₀ + s₀), own (q₀ + s₀ + c))
    have hfa : shell i ∈ labels tf := by simp [tf, labels]
    have hfb : own (q₀ + s₀) ∈ labels tf := by simp [tf, labels]
    have hfc : own (q₀ + (s₀ + c)) ∈ labels tf := by simp [tf, labels, Nat.add_assoc]
    refine ⟨fun hz => by omega, fun _ => ?_⟩
    by_cases hs0 : s₀ = 0
    · refine ⟨tf, tf, hmtf, hfa, by simpa [hs0] using hfb, hmtf, hfa, by simpa [hstep, hs0] using hfc, ?_⟩
      simp only [hstep, hs0, zero_add, Nat.add_zero] at hpi ⊢
      linarith only [hpi]
    · obtain ⟨f₁, f₂, hm₁, ha₁, hb₁, _, _, _, hprev⟩ := (ih (by omega)).2 (by omega)
      have hfee2 : 0 ≤ triFee M T hb hm C actual f₂ := triFee_nonneg M T hb hm C actual f₂
      have hfeeT : 0 ≤ triFee M T hb hm C actual tf := triFee_nonneg M T hb hm C actual tf
      have hrev : value M T hb (own (q₀ + s₀), shell i) + value M T hb (shell i, own (q₀ + s₀)) = 0 := by
        rw [value_rev M T hb]; ring
      have hsum : (∑ r ∈ Finset.range (s₀ + c), value M T hb (own (q₀ + r), own (q₀ + r + 1))) =
          (∑ r ∈ Finset.range s₀, value M T hb (own (q₀ + r), own (q₀ + r + 1))) +
          (∑ r ∈ Finset.range c, value M T hb (own (q₀ + s₀ + r), own (q₀ + s₀ + r + 1))) := by
        rw [Finset.sum_range_add]
        congr 1; apply Finset.sum_congr rfl; intro r _; simp [Nat.add_assoc]
      refine ⟨f₁, tf, hm₁, ha₁, hb₁, hmtf, hfa, by simpa [hstep] using hfc, ?_⟩
      rw [hstep, hsum, Nat.cast_add, add_mul, ← Nat.add_assoc]
      linarith only [hprev, hpi, hfee2, hfeeT, hrev]

include hm actual in
private theorem bridge_ineq (i : Fin 10) :
    let q₁ := «prefix» W (i.val + 1)
    let tb : Tri := (shell i, own q₁, shell (i + 1))
    labels tb ∈ S ∧ shell i ∈ labels tb ∧ shell (i + 1) ∈ labels tb ∧ own q₁ ∈ labels tb ∧
    value M T hb (shell i, own q₁) + value M T hb (own q₁, shell (i + 1)) +
      value M T hb (shell (i + 1), shell i) + 2 * triFee M T hb hm C actual tb ≤
      M.diagram.rho ^ 2 * maximumArea := by
  intro q₁ tb
  have hlab : labels tb = rimRow W i := by
    ext x; simp only [tb, labels, rimRow, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hmem : labels tb ∈ S := hlab ▸ bridge_mem_S M T C i
  have hp : proper tb = true := decide_eq_true ⟨shell_ne_own i q₁, shell_ne_succ i, own_ne_shell q₁ (i + 1)⟩
  have htm := tri_max M T hb hm C actual tb hp hmem
  exact ⟨hmem, by simp [tb, labels], by simp [tb, labels], by simp [tb, labels], htm⟩

private theorem rim_sum_shift (q a b : Nat) (hq : own q = own a) :
    (∑ r ∈ Finset.range b, value M T hb (own (q + r), own (q + r + 1))) =
      ∑ r ∈ Finset.range b, value M T hb (own (a + r), own (a + r + 1)) := by
  have hmod : ∀ r, own (q + r) = own (a + r) := fun r => by
    have h0 := congrArg Fin.val (Sum.inl.inj hq)
    simp only [own, Fin.ofNat] at h0 ⊢
    congr 1; apply Fin.ext
    change (q + r) % 18 = (a + r) % 18
    rw [Nat.add_mod, h0, ← Nat.add_mod]
  apply Finset.sum_congr rfl; intro r _
  rw [hmod r, Nat.add_assoc q, Nat.add_assoc a, hmod (r + 1)]

include hm actual in
private theorem sector_A_ineq (total : ∑ i : Fin 10, steps W i = 18) (s₀ : Fin 10) :
    ∀ L : Nat, 1 ≤ L → L ≤ 9 →
      let qStart := cyclicPrefix W s₀ 1
      let qEnd := cyclicPrefix W s₀ L
      let Msteps := qEnd - qStart
      ∃ f₁ f₂ : Tri,
        labels f₁ ∈ S ∧ shell s₀ ∈ labels f₁ ∧ own qStart ∈ labels f₁ ∧
        labels f₂ ∈ S ∧ shell (s₀ + Fin.ofNat 10 L) ∈ labels f₂ ∧ own qEnd ∈ labels f₂ ∧
        value M T hb (shell s₀, own qStart) +
          (∑ r ∈ Finset.range Msteps, value M T hb (own (qStart + r), own (qStart + r + 1))) +
          value M T hb (own qEnd, shell (s₀ + Fin.ofNat 10 L)) +
          (∑ t ∈ Finset.range L, value M T hb (shell (s₀ + (Fin.ofNat 10 (t + 1))), shell (s₀ + Fin.ofNat 10 t))) +
          triFee M T hb hm C actual f₁ + triFee M T hb hm C actual f₂ ≤
          ((L + Msteps : Nat) : ℝ) * (M.diagram.rho ^ 2 * maximumArea) := by
  intro L
  induction L with
  | zero => intro h; omega
  | succ L ih =>
    intro h1 h9
    have hown1 : own (cyclicPrefix W s₀ 1) = own («prefix» W (s₀.val + 1)) := by
      have hc : cyclicPrefix W s₀ 1 = «prefix» W (s₀.val + 1) := by
        rw [cyclicPrefix_add_split]
      rw [hc]
    by_cases hL0 : L = 0
    · subst hL0
      obtain ⟨hbm, hba, hbb, hbc, hbi⟩ := bridge_ineq M T hb hm C actual s₀
      set tb : Tri := (shell s₀, own («prefix» W (s₀.val + 1)), shell (s₀ + 1))
      have h1fin : Fin.ofNat 10 1 = 1 := rfl
      refine ⟨tb, tb, hbm, hba, hown1 ▸ hbc, hbm, h1fin.symm ▸ hbb, hown1 ▸ hbc, ?_⟩
      simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, Nat.add_zero,
        Finset.sum_range_one, Nat.zero_add, Nat.cast_one, one_mul, hown1]
      have h0fin : s₀ + Fin.ofNat 10 0 = s₀ := by apply Fin.ext; simp [Fin.ofNat]
      rw [h1fin, h0fin]
      linarith only [hbi]
    · have hLge : 1 ≤ L := by omega
      obtain ⟨f₁, f₂, hm₁, ha₁, hb₁, _, _, _, hprev⟩ := ih hLge (by omega)
      set iL : Fin 10 := s₀ + Fin.ofNat 10 L
      have hiL1 : s₀ + (Fin.ofNat 10 (L + 1)) = iL + 1 := by
        apply Fin.ext; simp only [iL, Fin.val_add, Fin.ofNat, Fin.val_one, Nat.add_mod, Nat.mod_mod]
        omega
      have hownL : own (cyclicPrefix W s₀ L) = own («prefix» W iL.val) :=
        cyclicPrefix_own W total s₀ L (by omega)
      have hownL1 : own (cyclicPrefix W s₀ (L + 1)) = own («prefix» W (iL.val + 1)) := by
        have hstep : cyclicPrefix W s₀ (L + 1) = cyclicPrefix W s₀ L + steps W iL := cyclicPrefix_succ W s₀ L
        have hpref : «prefix» W (iL.val + 1) = «prefix» W iL.val + steps W iL := by
          simp only [«prefix», Finset.sum_range_succ]; congr 2; apply Fin.ext; simp
        rw [hstep, hpref]
        have h0 := congrArg Fin.val (Sum.inl.inj hownL)
        simp only [own, Fin.ofNat] at h0 ⊢
        congr 1; apply Fin.ext
        change (cyclicPrefix W s₀ L + steps W iL) % 18 = («prefix» W iL.val + steps W iL) % 18
        rw [Nat.add_mod, h0, ← Nat.add_mod]
      obtain ⟨hbm, hba, hbb, hbc, hbi⟩ := bridge_ineq M T hb hm C actual iL
      set tb : Tri := (shell iL, own («prefix» W (iL.val + 1)), shell (iL + 1))
      have hqmono : cyclicPrefix W s₀ 1 ≤ cyclicPrefix W s₀ L := by
        unfold cyclicPrefix; apply Nat.add_le_add_left
        have : Finset.range 1 ⊆ Finset.range L := Finset.range_mono hLge
        exact Finset.sum_le_sum_of_subset this
      have hMsplit : cyclicPrefix W s₀ (L + 1) - cyclicPrefix W s₀ 1 =
          (cyclicPrefix W s₀ L - cyclicPrefix W s₀ 1) + steps W iL := by
        rw [cyclicPrefix_succ]; dsimp only [iL]; omega
      have hrim : (∑ r ∈ Finset.range (cyclicPrefix W s₀ (L + 1) - cyclicPrefix W s₀ 1),
          value M T hb (own (cyclicPrefix W s₀ 1 + r), own (cyclicPrefix W s₀ 1 + r + 1))) =
          (∑ r ∈ Finset.range (cyclicPrefix W s₀ L - cyclicPrefix W s₀ 1),
            value M T hb (own (cyclicPrefix W s₀ 1 + r), own (cyclicPrefix W s₀ 1 + r + 1))) +
          (∑ r ∈ Finset.range (steps W iL),
            value M T hb (own («prefix» W iL.val + r), own («prefix» W iL.val + r + 1))) := by
        rw [hMsplit, Finset.sum_range_add]
        congr 1
        have hqeq : cyclicPrefix W s₀ 1 + (cyclicPrefix W s₀ L - cyclicPrefix W s₀ 1) = cyclicPrefix W s₀ L := by omega
        have hshift := rim_sum_shift M T hb (cyclicPrefix W s₀ L) («prefix» W iL.val) (steps W iL) hownL
        rw [← hshift]
        apply Finset.sum_congr rfl; intro r _
        simp only [← Nat.add_assoc, hqeq]
      have hfan : value M T hb (shell iL, own («prefix» W iL.val)) +
          (∑ r ∈ Finset.range (steps W iL), value M T hb (own («prefix» W iL.val + r), own («prefix» W iL.val + r + 1))) +
          value M T hb (own («prefix» W (iL.val + 1)), shell iL) ≤
          (steps W iL : ℝ) * (M.diagram.rho ^ 2 * maximumArea) := by
        have hpref : «prefix» W (iL.val + 1) = «prefix» W iL.val + steps W iL := by
          simp only [«prefix», Finset.sum_range_succ]; congr 2; apply Fin.ext; simp
        rw [hpref]
        have hf := fan_ineq M T hb hm C actual iL ((W).width iL) (le_refl _)
        have hoff : offset W iL ((W).width iL) = steps W iL := rfl
        rw [hoff] at hf
        by_cases hs0 : steps W iL = 0
        · have hz := hf.1 hs0
          rw [hz, hs0, Nat.cast_zero, zero_mul]
        · obtain ⟨fa, fb, _, _, _, _, _, _, hfi⟩ := hf.2 (by omega)
          have hfa0 := triFee_nonneg M T hb hm C actual fa
          have hfb0 := triFee_nonneg M T hb hm C actual fb
          linarith only [hfi, hfa0, hfb0]
      have hrev1 : value M T hb (own (cyclicPrefix W s₀ L), shell iL) + value M T hb (shell iL, own («prefix» W iL.val)) = 0 := by
        rw [hownL, value_rev M T hb]; ring
      have hrev2 : value M T hb (own («prefix» W (iL.val + 1)), shell iL) + value M T hb (shell iL, own («prefix» W (iL.val + 1))) = 0 := by
        rw [value_rev M T hb]; ring
      have hfee2 : 0 ≤ triFee M T hb hm C actual f₂ := triFee_nonneg M T hb hm C actual f₂
      have hfeeB : 0 ≤ triFee M T hb hm C actual tb := triFee_nonneg M T hb hm C actual tb
      refine ⟨f₁, tb, hm₁, ha₁, hb₁, hbm, hiL1 ▸ hbb, hownL1 ▸ hbc, ?_⟩
      rw [hrim, Finset.sum_range_succ, hiL1, hownL1]
      have hcastN : ((L + 1 + (cyclicPrefix W s₀ (L + 1) - cyclicPrefix W s₀ 1) : Nat) : ℝ) =
          ((L + (cyclicPrefix W s₀ L - cyclicPrefix W s₀ 1) : Nat) : ℝ) + (steps W iL : ℝ) + 1 := by
        rw [hMsplit]; push_cast; ring
      rw [hcastN, add_mul, add_mul, one_mul]
      linarith only [hprev, hfan, hbi, hrev1, hrev2, hfee2, hfeeB]

include hm actual in
private theorem sector_B_ineq (total : ∑ i : Fin 10, steps W i = 18) (s₀ : Fin 10)
    (L : Nat) (h1 : 1 ≤ L) (h9 : L ≤ 9) :
    let qStart := cyclicPrefix W s₀ 0
    let qEnd := cyclicPrefix W s₀ (L + 1)
    let Msteps := qEnd - qStart
    ∃ f₁ f₂ : Tri,
      labels f₁ ∈ S ∧ shell s₀ ∈ labels f₁ ∧ own qStart ∈ labels f₁ ∧
      labels f₂ ∈ S ∧ shell (s₀ + Fin.ofNat 10 L) ∈ labels f₂ ∧ own qEnd ∈ labels f₂ ∧
      value M T hb (shell s₀, own qStart) +
        (∑ r ∈ Finset.range Msteps, value M T hb (own (qStart + r), own (qStart + r + 1))) +
        value M T hb (own qEnd, shell (s₀ + Fin.ofNat 10 L)) +
        (∑ t ∈ Finset.range L, value M T hb (shell (s₀ + (Fin.ofNat 10 (t + 1))), shell (s₀ + Fin.ofNat 10 t))) +
        triFee M T hb hm C actual f₁ + triFee M T hb hm C actual f₂ ≤
        ((L + Msteps : Nat) : ℝ) * (M.diagram.rho ^ 2 * maximumArea) := by
  obtain ⟨fa₁, fa₂, hma₁, haa₁, hba₁, hma₂, haa₂, hba₂, hsecA⟩ :=
    sector_A_ineq M T hb hm C actual total s₀ L h1 h9
  set iL : Fin 10 := s₀ + Fin.ofNat 10 L
  have hq0 : cyclicPrefix W s₀ 0 = «prefix» W s₀.val := by simp [cyclicPrefix]
  have hq1 : cyclicPrefix W s₀ 1 = «prefix» W s₀.val + steps W s₀ := by
    rw [cyclicPrefix_succ, hq0]; simp
  have hqL_ge : cyclicPrefix W s₀ 1 ≤ cyclicPrefix W s₀ L := by
    unfold cyclicPrefix; apply Nat.add_le_add_left
    exact Finset.sum_le_sum_of_subset (Finset.range_mono h1)
  have hqL1 : cyclicPrefix W s₀ (L + 1) = cyclicPrefix W s₀ L + steps W iL := cyclicPrefix_succ W s₀ L
  have hownL : own (cyclicPrefix W s₀ L) = own («prefix» W iL.val) :=
    cyclicPrefix_own W total s₀ L (by omega)
  have hownL1 : own (cyclicPrefix W s₀ (L + 1)) = own («prefix» W iL.val + steps W iL) := by
    rw [hqL1]
    have h0 := congrArg Fin.val (Sum.inl.inj hownL)
    simp only [own, Fin.ofNat] at h0 ⊢
    congr 1; apply Fin.ext
    change (cyclicPrefix W s₀ L + steps W iL) % 18 = («prefix» W iL.val + steps W iL) % 18
    rw [Nat.add_mod, h0, ← Nat.add_mod]
  -- Left endpoint fan (shell s₀)
  have hLeft : ∃ g₁ : Tri, labels g₁ ∈ S ∧ shell s₀ ∈ labels g₁ ∧ own (cyclicPrefix W s₀ 0) ∈ labels g₁ ∧
      value M T hb (shell s₀, own (cyclicPrefix W s₀ 0)) +
      (∑ r ∈ Finset.range (steps W s₀), value M T hb (own (cyclicPrefix W s₀ 0 + r), own (cyclicPrefix W s₀ 0 + r + 1))) +
      value M T hb (own (cyclicPrefix W s₀ 1), shell s₀) + triFee M T hb hm C actual g₁ ≤
      (steps W s₀ : ℝ) * (M.diagram.rho ^ 2 * maximumArea) + triFee M T hb hm C actual fa₁ := by
    by_cases hs0 : steps W s₀ = 0
    · have hqeq : cyclicPrefix W s₀ 1 = cyclicPrefix W s₀ 0 := by rw [hq1, hq0, hs0, add_zero]
      refine ⟨fa₁, hma₁, haa₁, hqeq ▸ hba₁, ?_⟩
      simp only [hs0, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, hqeq]
      rw [value_rev M T hb]; linarith
    · have hf := fan_ineq M T hb hm C actual s₀ ((W).width s₀) (le_refl _)
      have hoff : offset W s₀ ((W).width s₀) = steps W s₀ := rfl
      rw [hoff] at hf
      obtain ⟨u₁, u₂, hmu₁, hau₁, hbu₁, _, _, _, hfi⟩ := hf.2 (by omega)
      have hu₂ : 0 ≤ triFee M T hb hm C actual u₂ := triFee_nonneg M T hb hm C actual u₂
      have hfa₁0 : 0 ≤ triFee M T hb hm C actual fa₁ := triFee_nonneg M T hb hm C actual fa₁
      refine ⟨u₁, hmu₁, hau₁, hq0.symm ▸ hbu₁, ?_⟩
      rw [hq0, hq1]
      linarith only [hfi, hu₂, hfa₁0]
  -- Right endpoint fan (shell iL)
  have hRight : ∃ g₂ : Tri, labels g₂ ∈ S ∧ shell iL ∈ labels g₂ ∧ own (cyclicPrefix W s₀ (L + 1)) ∈ labels g₂ ∧
      value M T hb (shell iL, own (cyclicPrefix W s₀ L)) +
      (∑ r ∈ Finset.range (steps W iL), value M T hb (own (cyclicPrefix W s₀ L + r), own (cyclicPrefix W s₀ L + r + 1))) +
      value M T hb (own (cyclicPrefix W s₀ (L + 1)), shell iL) + triFee M T hb hm C actual g₂ ≤
      (steps W iL : ℝ) * (M.diagram.rho ^ 2 * maximumArea) + triFee M T hb hm C actual fa₂ := by
    by_cases hsL : steps W iL = 0
    · have hqeq : cyclicPrefix W s₀ (L + 1) = cyclicPrefix W s₀ L := by rw [hqL1, hsL, add_zero]
      refine ⟨fa₂, hma₂, haa₂, hqeq ▸ hba₂, ?_⟩
      simp only [hsL, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, hqeq]
      rw [value_rev M T hb]; linarith
    · have hf := fan_ineq M T hb hm C actual iL ((W).width iL) (le_refl _)
      have hoff : offset W iL ((W).width iL) = steps W iL := rfl
      rw [hoff] at hf
      obtain ⟨u₁, u₂, _, _, _, hmu₂, hau₂, hbu₂, hfi⟩ := hf.2 (by omega)
      have hu₁ : 0 ≤ triFee M T hb hm C actual u₁ := triFee_nonneg M T hb hm C actual u₁
      have hfa₂0 : 0 ≤ triFee M T hb hm C actual fa₂ := triFee_nonneg M T hb hm C actual fa₂
      have hshift := rim_sum_shift M T hb (cyclicPrefix W s₀ L) («prefix» W iL.val) (steps W iL) hownL
      refine ⟨u₂, hmu₂, hau₂, hownL1.symm ▸ hbu₂, ?_⟩
      rw [hownL, hownL1, hshift]
      linarith only [hfi, hu₁, hfa₂0]
  obtain ⟨g₁, hmg₁, hag₁, hbg₁, hL_ineq⟩ := hLeft
  obtain ⟨g₂, hmg₂, hag₂, hbg₂, hR_ineq⟩ := hRight
  have hMtot : cyclicPrefix W s₀ (L + 1) - cyclicPrefix W s₀ 0 =
      steps W s₀ + (cyclicPrefix W s₀ L - cyclicPrefix W s₀ 1) + steps W iL := by omega
  have hrim : (∑ r ∈ Finset.range (cyclicPrefix W s₀ (L + 1) - cyclicPrefix W s₀ 0),
      value M T hb (own (cyclicPrefix W s₀ 0 + r), own (cyclicPrefix W s₀ 0 + r + 1))) =
      (∑ r ∈ Finset.range (steps W s₀), value M T hb (own (cyclicPrefix W s₀ 0 + r), own (cyclicPrefix W s₀ 0 + r + 1))) +
      (∑ r ∈ Finset.range (cyclicPrefix W s₀ L - cyclicPrefix W s₀ 1),
        value M T hb (own (cyclicPrefix W s₀ 1 + r), own (cyclicPrefix W s₀ 1 + r + 1))) +
      (∑ r ∈ Finset.range (steps W iL), value M T hb (own (cyclicPrefix W s₀ L + r), own (cyclicPrefix W s₀ L + r + 1))) := by
    rw [hMtot, Finset.sum_range_add, Finset.sum_range_add]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl; intro r _
      have heq : cyclicPrefix W s₀ 0 + (steps W s₀ + r) = cyclicPrefix W s₀ 1 + r := by omega
      rw [heq]
    · apply Finset.sum_congr rfl; intro r _
      have heq : cyclicPrefix W s₀ 0 + (steps W s₀ + (cyclicPrefix W s₀ L - cyclicPrefix W s₀ 1) + r) =
          cyclicPrefix W s₀ L + r := by omega
      rw [heq]
  have hrev1 : value M T hb (own (cyclicPrefix W s₀ 1), shell s₀) + value M T hb (shell s₀, own (cyclicPrefix W s₀ 1)) = 0 := by
    rw [value_rev M T hb]; ring
  have hrev2 : value M T hb (own (cyclicPrefix W s₀ L), shell iL) + value M T hb (shell iL, own (cyclicPrefix W s₀ L)) = 0 := by
    rw [value_rev M T hb]; ring
  refine ⟨g₁, g₂, hmg₁, hag₁, hbg₁, hmg₂, hag₂, hbg₂, ?_⟩
  rw [hrim]
  have hcastN : ((L + (cyclicPrefix W s₀ (L + 1) - cyclicPrefix W s₀ 0) : Nat) : ℝ) =
      ((L + (cyclicPrefix W s₀ L - cyclicPrefix W s₀ 1) : Nat) : ℝ) + (steps W s₀ : ℝ) + (steps W iL : ℝ) := by
    rw [hMtot]; push_cast; ring
  rw [hcastN, add_mul, add_mul]
  linarith only [hsecA, hL_ineq, hR_ineq, hrev1, hrev2]

private theorem huge_max : maximumArea ≤ 12990381057 / 10 ^ 10 := by
  unfold maximumArea
  have upper : Real.sqrt 3 ≤ (12990381057 / 10 ^ 10 : ℝ) * 4 / 3 := by rw [Real.sqrt_le_iff]; norm_num
  linarith only [upper]

private theorem scale_max (f : Nat) (p : ℚ) (positive : 0 ≤ p) :
    (f : ℝ) * (M.diagram.rho ^ 2 * maximumArea) + (p : ℝ) * M.diagram.rho ^ 2 ≤
      ((f : ℝ) * (12990381057 / 10 ^ 10) + (p : ℝ)) * U ^ 2 := by
  have spare := mul_le_mul_of_nonneg_left huge_max (show 0 ≤ (f : ℝ) * M.diagram.rho ^ 2 by positivity)
  have rise := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le 2)
    (show 0 ≤ (f : ℝ) * (12990381057 / 10 ^ 10) + (p : ℝ) by have hp : (0 : ℝ) ≤ (p : ℝ) := Rat.cast_nonneg.mpr positive; positivity)
  linarith only [spare, rise]

private theorem close_direct {n : Nat} (how : n = 3 ∨ n = 4) (F : Nat) (base : Nat) (j : Fin 17)
    (closeFee : within n j F = true)
    (lengths : sqDist (z (own base)) (z (own (base + (j.val + 1)))) ≤ (2 * (n : ℝ) * U) ^ 2)
    (each : ∀ i < count n,
      (∑ r ∈ Finset.range (18 - (j.val + 1)),
        value M T hb (own (base + (j.val + 1) + r), own (base + (j.val + 1) + r + 1))) +
      cross (z (own base)) (z (own (base + (j.val + 1)))) / 2 +
      (rate n i : ℝ) * sqDist (z (own base)) (z (own (base + (j.val + 1)))) ≤
      (F : ℝ) * (areaMax : ℝ) * U ^ 2 + ((n : ℝ) / (u i : ℝ) - (fee n : ℝ)) * U ^ 2) :
    Real.pi < arcTurn D (J base) 0 (j.val + 1) := by
  by_contra! short
  let m := j.val + 1
  let k := 18 - m
  let a := z (own base)
  let b := z (own (base + m))
  let q := amount n j
  let g := arcTurn D (J base) 0 m
  let h := Real.sqrt (length a * length b)
  have upto : (F : Int) ≤ q := of_decide_eq_true closeFee
  have q0 : 0 ≤ q := by omega
  have budget : m + k = 18 := by dsimp [m, k]; omega
  have npos : 0 < m := by dsimp [m]; omega
  obtain ⟨g0, first, last, foot, crossed, chord⟩ :=
    DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.coordinates M T hb base m npos k budget
  have complement := DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.total M T hb base m k budget
  have hsum_arc : (∑ r ∈ Finset.range k, value M T hb (own (base + m + r), own (base + m + r + 1))) =
      arcCross D (J base) m k / 2 := by
    have hinj : Set.InjOn (fun r : Nat => (own (base + m + r), own (base + m + r + 1))) (Finset.range k) := by
      intro x hx y hy eq
      have left := congrArg (fun e : Edge => I e.1) eq
      change I (own (base + m + x)) = I (own (base + m + y)) at left
      rw [DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.ownAt M T hb (base + m) x,
        DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.ownAt M T hb (base + m) y] at left
      exact path_injOn D (J (base + m)) (k := k) (by omega) hx hy (M.diagram.boundary.owner_injective left)
    rw [← Finset.sum_image hinj]
    exact DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.sum M T hb base m k (by omega)
  have cf : (F : ℝ) ≤ (q.toNat : ℝ) := by exact_mod_cast (show F ≤ q.toNat by omega)
  have slack := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cf (by norm_num [areaMax] : 0 ≤ (areaMax : ℝ))) (sq_nonneg U)
  let src : DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorCell.Source lines n m q.toNat := {
    angle := g, geom := h, chordSq := sqDist a b, outside := arcCross D (J base) m k / 2,
    lowAngle := g0, shortAngle := short, firstLength := first, otherLength := last, geom0 := Real.sqrt_nonneg _,
    footprint := foot, chordFloor := chord, chainCap := lengths,
    side := by
      intro p member
      have ok := List.all_eq_true.mp DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorBank.line_prices p member
      have fit := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
      have aff := DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorPhase.affine D
        (M.diagram.rho_lt.trans radius_lt_upperRadius) (J base) m k _ _ fit.1 fit.2 (Bool.and_eq_true_iff.mp ok).2
      change (p.1 : ℝ) * (2 * Real.pi - g) - (k : ℝ) * (p.2 : ℝ) ≤ _
      rw [show 2 * Real.pi - g = arcTurn D (J base) m k by dsimp [g]; linarith only [complement]]
      linarith only [aff],
    paid := by
      intro i ix
      have truePrice := each i ix
      rw [hsum_arc] at truePrice
      change arcCross D (J base) m k / 2 + cross a b / 2 + (rate n i : ℝ) * sqDist a b ≤ _ at truePrice
      change cross a b = h ^ 2 * Real.sin g at crossed
      rw [crossed] at truePrice
      linarith only [slack, truePrice] }
  have verified : DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorCell.accept lines n m q = true := by
    rcases how with rfl | rfl
    · exact DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorBank.sound3 j
    · exact DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorBank.sound4 j
  rw [DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorCell.accept, ite_eq_right (not_lt_of_ge q0)] at verified
  exact DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorCell.impossible src
    DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorBank.line_prices verified

include hm actual in
private theorem side_turn_of_core (s₀ : Fin 10) (L : Nat) (h1 : 1 ≤ L) (h9 : L ≤ 9)
    (path : Route) (fs : Finset Tri) (pay : Fin (path.n - 2) → Tri)
    (hcore : checkCore C s₀ L (innerRods path) fs pay = true)
    (hstart : routeFirst path = shell (s₀ + Fin.ofNat 10 L))
    (hend : routeLast path = shell s₀)
    (base : Nat) (j : Fin 17)
    (qStart qEnd : Nat) (hqStart : own qStart = own (base + (j.val + 1))) (hqEnd : own qEnd = own base)
    (hMsteps : qEnd - qStart = 18 - (j.val + 1))
    (f₁ f₂ : Tri)
    (hmf₁ : labels f₁ ∈ S) (ha₁ : shell s₀ ∈ labels f₁) (hb₁ : own qStart ∈ labels f₁)
    (hmf₂ : labels f₂ ∈ S) (ha₂ : shell (s₀ + Fin.ofNat 10 L) ∈ labels f₂) (hb₂ : own qEnd ∈ labels f₂)
    (hsec : value M T hb (shell s₀, own qStart) +
      (∑ r ∈ Finset.range (qEnd - qStart), value M T hb (own (qStart + r), own (qStart + r + 1))) +
      value M T hb (own qEnd, shell (s₀ + Fin.ofNat 10 L)) +
      (∑ t ∈ Finset.range L, value M T hb (shell (s₀ + (Fin.ofNat 10 (t + 1))), shell (s₀ + Fin.ofNat 10 t))) +
      triFee M T hb hm C actual f₁ + triFee M T hb hm C actual f₂ ≤
      ((L + (qEnd - qStart) : Nat) : ℝ) * (M.diagram.rho ^ 2 * maximumArea))
    (hwithin : within path.n j (fs.card + L + (18 - (j.val + 1))) = true) :
    Real.pi < arcTurn D (J base) 0 (j.val + 1) := by
  obtain ⟨hclen, hcacc⟩ := core_account M T hb hm C actual s₀ L (by omega) (innerRods path) fs pay hcore
  have hlen_end : length (vsub (z (shell s₀)) (z (own (base + (j.val + 1))))) ≤ 2 * U := by
    rw [← hqStart]
    exact rod_length_le M T hb hm C actual f₁ hmf₁ (shell_ne_own s₀ qStart) ha₁ hb₁
  have hlen_start : length (vsub (z (own base)) (z (shell (s₀ + Fin.ofNat 10 L)))) ≤ 2 * U := by
    rw [← hqEnd]
    exact rod_length_le M T hb hm C actual f₂ hmf₂ (own_ne_shell qEnd _) hb₂ ha₂
  have hsh_cancel : (∑ t ∈ Finset.range L, value M T hb (shell (s₀ + Fin.ofNat 10 t), shell (s₀ + (Fin.ofNat 10 (t + 1))))) +
      (∑ t ∈ Finset.range L, value M T hb (shell (s₀ + (Fin.ofNat 10 (t + 1))), shell (s₀ + Fin.ofNat 10 t))) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro t _
    rw [value_rev M T hb]; ring
  have hrim_eq : (∑ r ∈ Finset.range (qEnd - qStart), value M T hb (own (qStart + r), own (qStart + r + 1))) =
      ∑ r ∈ Finset.range (18 - (j.val + 1)), value M T hb (own (base + (j.val + 1) + r), own (base + (j.val + 1) + r + 1)) := by
    rw [hMsteps]
    exact rim_sum_shift M T hb qStart (base + (j.val + 1)) (18 - (j.val + 1)) hqStart
  cases path with
  | three p s =>
    dsimp only [Route.n] at hwithin hclen hcacc ⊢
    dsimp only [routeFirst, routeLast] at hstart hend; subst hstart; subst hend
    have he1 : length (vsub (z (shell (s₀ + Fin.ofNat 10 L))) (z (shell s₀))) ≤ 2 * U := hclen 0
    have hltot : length (vsub (z (own base)) (z (own (base + (j.val + 1))))) ≤ 2 * 3 * U := by
      have t1 := length_vsub_triangle (z (own base)) (z (shell (s₀ + Fin.ofNat 10 L))) (z (own (base + (j.val + 1))))
      have t2 := length_vsub_triangle (z (shell (s₀ + Fin.ofNat 10 L))) (z (shell s₀)) (z (own (base + (j.val + 1))))
      linarith only [hlen_start, he1, hlen_end, t1, t2]
    have hcap := pow_le_pow_left₀ (length_nonneg _) hltot 2
    rw [length_sq] at hcap
    have hcap' : sqDist (z (own base)) (z (own (base + (j.val + 1)))) ≤ (2 * ((3 : Nat) : ℝ) * U) ^ 2 := by
      have heq : sqDist (z (own base)) (z (own (base + (j.val + 1)))) =
          DiskCovering.Geometry.Basic.sqNorm (vsub (z (own base)) (z (own (base + (j.val + 1))))) := by
        unfold sqDist DiskCovering.Geometry.Basic.sqNorm vsub; ring
      rw [heq]; simpa only [Nat.cast_ofNat] using hcap
    apply close_direct M T hb (Or.inl rfl) (fs.card + L + (18 - (j.val + 1))) base j hwithin hcap'
    intro i hi
    let ii : Fin 57 := ⟨i, hi⟩
    let u₀ := tick ii.val
    have hrange : 0 < u₀ ∧ u₀ ^ 2 < 3 ∧ 0 ≤ 3 / u₀ - 7 / 20 := by
      unfold u₀ DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.tick
      have h1' : (ii.val : ℚ) + 1 ≤ 57 := by exact_mod_cast ii.isLt
      have h0' : (0 : ℚ) < (ii.val : ℚ) + 1 := by positivity
      refine ⟨by positivity, ?_, ?_⟩
      · rw [div_pow, div_lt_iff₀ (by norm_num)]; nlinarith
      · rw [sub_nonneg, le_div_iff₀ (by positivity)]; nlinarith
    obtain ⟨u0, small, budget⟩ := hrange
    have htk := (DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.three_ticks ii).2
    have hca := hcacc u₀ (7 / 60) u0 htk
    have hr1 := rod_half_edge M T hb hm C actual f₁ hmf₁ (shell_ne_own s₀ qStart) ha₁ hb₁ u₀ (7 / 60) u0 htk
    have hr2 := rod_half_edge M T hb hm C actual f₂ hmf₂ (own_ne_shell qEnd _) hb₂ ha₂ u₀ (7 / 60) u0 htk
    have hcomb : (∑ r ∈ Finset.range (18 - (j.val + 1)),
          value M T hb (own (base + (j.val + 1) + r), own (base + (j.val + 1) + r + 1))) +
        (value M T hb (own base, shell (s₀ + Fin.ofNat 10 L)) +
          value M T hb (shell (s₀ + Fin.ofNat 10 L), shell s₀) +
          value M T hb (shell s₀, own (base + (j.val + 1)))) +
        (energy M T hb (own base, shell (s₀ + Fin.ofNat 10 L)) +
          energy M T hb (shell (s₀ + Fin.ofNat 10 L), shell s₀) +
          energy M T hb (shell s₀, own (base + (j.val + 1)))) / (4 * (u₀ : ℝ)) ≤
        ((fs.card + L + (18 - (j.val + 1)) : Nat) : ℝ) * (M.diagram.rho ^ 2 * maximumArea) +
        ((3 / u₀ - 7 / 20 : ℚ) : ℝ) * M.diagram.rho ^ 2 := by
      change _ + (∑ i : Fin 1, value M T hb (innerRods (Route.three (shell (s₀ + Fin.ofNat 10 L)) (shell s₀)) i)) +
        (∑ i : Fin 1, energy M T hb (innerRods (Route.three (shell (s₀ + Fin.ofNat 10 L)) (shell s₀)) i)) / (4 * (u₀ : ℝ)) ≤
        (fs.card : ℝ) * (M.diagram.rho ^ 2 * maximumArea) + ((1 : Nat) : ℝ) * _ at hca
      rw [Fin.sum_univ_one, Fin.sum_univ_one, Nat.cast_one, one_mul] at hca
      change _ + value M T hb (shell (s₀ + Fin.ofNat 10 L), shell s₀) +
        energy M T hb (shell (s₀ + Fin.ofNat 10 L), shell s₀) / (4 * (u₀ : ℝ)) ≤ _ at hca
      rw [hqStart] at hr1; rw [hqEnd] at hr2
      rw [hrim_eq, hqStart, hqEnd, hMsteps] at hsec
      have hcastF : ((fs.card + L + (18 - (j.val + 1)) : Nat) : ℝ) =
          (fs.card : ℝ) + ((L + (18 - (j.val + 1)) : Nat) : ℝ) := by push_cast; ring
      rw [hcastF, add_mul]
      have h3q : ((3 / u₀ - 7 / 20 : ℚ) : ℝ) = 3 * (1 / (u₀ : ℝ) - ((7 / 60 : ℚ) : ℝ)) := by push_cast; ring
      rw [h3q]
      simp only [add_div] at hca ⊢
      linarith only [hca, hsec, hr1, hr2, hsh_cancel]
    have henv := Caps.Quad.B18Actual.QuadSquare.chain_abs
      (z (own base)) (z (shell (s₀ + Fin.ofNat 10 L))) (z (shell s₀)) (z (own (base + (j.val + 1))))
      (Rat.cast_pos.mpr u0) (by exact_mod_cast small : (u₀ : ℝ) ^ 2 < 3)
    have hsc := scale_max M (fs.card + L + (18 - (j.val + 1))) (3 / u₀ - 7 / 20) budget
    have hcut : -Classification.ThreeEdge.cutArea (z (own base)) (z (shell (s₀ + Fin.ofNat 10 L)))
        (z (shell s₀)) (z (own (base + (j.val + 1)))) ≤ _ := (neg_le_abs _).trans henv
    dsimp only [Classification.ThreeEdge.cutArea] at hcut
    simp only [rate, u, u₀, ii, DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.tick,
      Caps.Quad.B18Actual.QuadSquare.chordPrice, areaMax, fee, ite_true,
      Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast, Nat.cast_ofNat] at hcomb hsc hcut ⊢
    dsimp only [value, energy] at hcomb ⊢
    simp only [div_eq_mul_inv, add_mul, sub_mul] at hcomb hsc hcut ⊢
    linarith only [hcomb, hcut, hsc]
  | four p s t =>
    dsimp only [Route.n] at hwithin hclen hcacc ⊢
    dsimp only [routeFirst, routeLast] at hstart hend; subst hstart; subst hend
    have he1 : length (vsub (z (shell (s₀ + Fin.ofNat 10 L))) (z s)) ≤ 2 * U := hclen 0
    have he2 : length (vsub (z s) (z (shell s₀))) ≤ 2 * U := hclen 1
    have hltot : length (vsub (z (own base)) (z (own (base + (j.val + 1))))) ≤ 2 * 4 * U := by
      have t1 := length_vsub_triangle (z (own base)) (z (shell (s₀ + Fin.ofNat 10 L))) (z (own (base + (j.val + 1))))
      have t2 := length_vsub_triangle (z (shell (s₀ + Fin.ofNat 10 L))) (z s) (z (own (base + (j.val + 1))))
      have t3 := length_vsub_triangle (z s) (z (shell s₀)) (z (own (base + (j.val + 1))))
      linarith only [hlen_start, he1, he2, hlen_end, t1, t2, t3]
    have hcap := pow_le_pow_left₀ (length_nonneg _) hltot 2
    rw [length_sq] at hcap
    have hcap' : sqDist (z (own base)) (z (own (base + (j.val + 1)))) ≤ (2 * ((4 : Nat) : ℝ) * U) ^ 2 := by
      have heq : sqDist (z (own base)) (z (own (base + (j.val + 1)))) =
          DiskCovering.Geometry.Basic.sqNorm (vsub (z (own base)) (z (own (base + (j.val + 1))))) := by
        unfold sqDist DiskCovering.Geometry.Basic.sqNorm vsub; ring
      rw [heq]; simpa only [Nat.cast_ofNat] using hcap
    apply close_direct M T hb (Or.inr rfl) (fs.card + L + (18 - (j.val + 1))) base j hwithin hcap'
    intro i hi
    let ii : Fin 41 := ⟨i, hi⟩
    let u₀ := tick ii.val
    have hrange : 0 < u₀ ∧ u₀ ^ 2 < 1 ∧ 0 ≤ 4 / u₀ - 1 / 2 := by
      unfold u₀ DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.tick
      have h1' : (ii.val : ℚ) + 1 ≤ 41 := by exact_mod_cast ii.isLt
      have h0' : (0 : ℚ) < (ii.val : ℚ) + 1 := by positivity
      refine ⟨by positivity, ?_, ?_⟩
      · rw [div_pow, div_lt_iff₀ (by norm_num)]; nlinarith
      · rw [sub_nonneg, le_div_iff₀ (by positivity)]; nlinarith
    obtain ⟨u0, small, budget⟩ := hrange
    have htk := (DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.four_ticks ii).2
    have hca := hcacc u₀ (1 / 8) u0 htk
    have hr1 := rod_half_edge M T hb hm C actual f₁ hmf₁ (shell_ne_own s₀ qStart) ha₁ hb₁ u₀ (1 / 8) u0 htk
    have hr2 := rod_half_edge M T hb hm C actual f₂ hmf₂ (own_ne_shell qEnd _) hb₂ ha₂ u₀ (1 / 8) u0 htk
    have hcomb : (∑ r ∈ Finset.range (18 - (j.val + 1)),
          value M T hb (own (base + (j.val + 1) + r), own (base + (j.val + 1) + r + 1))) +
        (value M T hb (own base, shell (s₀ + Fin.ofNat 10 L)) +
          value M T hb (shell (s₀ + Fin.ofNat 10 L), s) + value M T hb (s, shell s₀) +
          value M T hb (shell s₀, own (base + (j.val + 1)))) +
        (energy M T hb (own base, shell (s₀ + Fin.ofNat 10 L)) +
          energy M T hb (shell (s₀ + Fin.ofNat 10 L), s) + energy M T hb (s, shell s₀) +
          energy M T hb (shell s₀, own (base + (j.val + 1)))) / (4 * (u₀ : ℝ)) ≤
        ((fs.card + L + (18 - (j.val + 1)) : Nat) : ℝ) * (M.diagram.rho ^ 2 * maximumArea) +
        ((4 / u₀ - 1 / 2 : ℚ) : ℝ) * M.diagram.rho ^ 2 := by
      change _ + (∑ i : Fin 2, value M T hb (innerRods (Route.four (shell (s₀ + Fin.ofNat 10 L)) s (shell s₀)) i)) +
        (∑ i : Fin 2, energy M T hb (innerRods (Route.four (shell (s₀ + Fin.ofNat 10 L)) s (shell s₀)) i)) / (4 * (u₀ : ℝ)) ≤
        (fs.card : ℝ) * (M.diagram.rho ^ 2 * maximumArea) + ((2 : Nat) : ℝ) * _ at hca
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Nat.cast_ofNat] at hca
      change _ + (value M T hb (shell (s₀ + Fin.ofNat 10 L), s) + value M T hb (s, shell s₀)) +
        (energy M T hb (shell (s₀ + Fin.ofNat 10 L), s) + energy M T hb (s, shell s₀)) / (4 * (u₀ : ℝ)) ≤ _ at hca
      rw [hqStart] at hr1; rw [hqEnd] at hr2
      rw [hrim_eq, hqStart, hqEnd, hMsteps] at hsec
      have hcastF : ((fs.card + L + (18 - (j.val + 1)) : Nat) : ℝ) =
          (fs.card : ℝ) + ((L + (18 - (j.val + 1)) : Nat) : ℝ) := by push_cast; ring
      rw [hcastF, add_mul]
      have h4q : ((4 / u₀ - 1 / 2 : ℚ) : ℝ) = 4 * (1 / (u₀ : ℝ) - ((1 / 8 : ℚ) : ℝ)) := by push_cast; ring
      rw [h4q]
      simp only [add_div] at hca ⊢
      linarith only [hca, hsec, hr1, hr2, hsh_cancel]
    have henv := DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.envelope
      (z (own base)) (z (shell (s₀ + Fin.ofNat 10 L))) (z s) (z (shell s₀)) (z (own (base + (j.val + 1))))
      (Rat.cast_pos.mpr u0) (by exact_mod_cast small : (u₀ : ℝ) ^ 2 < 1)
    have hsc := scale_max M (fs.card + L + (18 - (j.val + 1))) (4 / u₀ - 1 / 2) budget
    have hcut : -DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.cut
        (z (own base)) (z (shell (s₀ + Fin.ofNat 10 L))) (z s) (z (shell s₀)) (z (own (base + (j.val + 1)))) ≤ _ :=
      (neg_le_abs _).trans henv
    dsimp only [DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.cut] at hcut
    simp only [rate, u, u₀, ii, DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.tick,
      DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.charge,
      areaMax, fee, show ¬(4 = 3) by decide, ite_false,
      Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast, Nat.cast_ofNat] at hcomb hsc hcut ⊢
    dsimp only [value, energy] at hcomb ⊢
    simp only [div_eq_mul_inv, add_mul, sub_mul] at hcomb hsc hcut ⊢
    linarith only [hcomb, hcut, hsc]

private theorem forbiddenMask_spec (n diff c1 c2 m : Nat)
    (hbit : (forbiddenMask n diff c1 c2).testBit m = true) :
    0 < m ∧ m < 18 ∧
    within n (Fin.ofNat 17 (m - 1)) (c1 + (10 - diff) + (18 - m)) = true ∧
    within n (TenSeparatorScan.opposite (Fin.ofNat 17 (m - 1))) (c2 + diff + m) = true := by
  have hfold : ∀ (l : List Nat) (acc : Nat),
      (∀ k, acc.testBit k = true → 0 < k ∧ k < 18 ∧
        within n (Fin.ofNat 17 (k - 1)) (c1 + (10 - diff) + (18 - k)) = true ∧
        within n (TenSeparatorScan.opposite (Fin.ofNat 17 (k - 1))) (c2 + diff + k) = true) →
      (∀ j ∈ l, j < 17) →
      ∀ k, (l.foldl (fun mask j =>
        let m := j + 1
        let fj : Fin 17 := Fin.ofNat 17 j
        let f1 := c1 + (10 - diff) + (18 - m)
        let f2 := c2 + diff + m
        if within n fj f1 && within n (TenSeparatorScan.opposite fj) f2 then
          mask ||| (1 <<< m)
        else mask) acc).testBit k = true →
      0 < k ∧ k < 18 ∧
        within n (Fin.ofNat 17 (k - 1)) (c1 + (10 - diff) + (18 - k)) = true ∧
        within n (TenSeparatorScan.opposite (Fin.ofNat 17 (k - 1))) (c2 + diff + k) = true := by
    intro l
    induction l with
    | nil => intro acc hacc _ k hk; exact hacc k hk
    | cons j js ih =>
      intro acc hacc hlt k hk
      apply ih _ _ (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) k hk
      intro k' hk'
      have hj : j < 17 := hlt j List.mem_cons_self
      dsimp only at hk'
      split_ifs at hk' with hcond
      · rw [Nat.testBit_or, Bool.or_eq_true] at hk'
        rcases hk' with h1 | h2
        · exact hacc k' h1
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h2
          have hge : j + 1 ≤ k' := of_decide_eq_true h2.1
          have hsub : k' - (j + 1) = 0 := by
            cases hm : k' - (j + 1) with
            | zero => rfl
            | succ d => rw [hm, Nat.testBit_succ] at h2; simp at h2
          have hkeq : k' = j + 1 := by omega
          subst hkeq
          obtain ⟨hw1, hw2⟩ := Bool.and_eq_true_iff.mp hcond
          refine ⟨by omega, by omega, ?_, ?_⟩
          · simpa [Nat.add_sub_cancel] using hw1
          · simpa [Nat.add_sub_cancel] using hw2
      · exact hacc k' hk'
  exact hfold (List.range 17) 0 (fun k hk => by simp at hk) (fun j hj => List.mem_range.mp hj) m hbit

private theorem coreCandidates_spec (C : Finset (Finset Site)) (vC : Adj) (s₀ : Fin 10) (L : Nat)
    (path : Route) {c : Nat} (h : coreCandidates C vC s₀ L path = some c) :
    ∃ (fs : Finset Tri) (pay : Fin (path.n - 2) → Tri),
      checkCore C s₀ L (innerRods path) fs pay = true ∧ fs.card = c := by
  unfold coreCandidates at h
  obtain ⟨⟨fs, pay⟩, hfind, hcard⟩ := Option.map_eq_some_iff.mp h
  have hok := List.find?_some hfind
  exact ⟨fs, pay, hok, hcard⟩

private theorem route_rev_n (p : Route) : p.rev.n = p.n := by
  cases p <;> rfl

private theorem prefix_mono_le (w : Word) {a b : Nat} (h : a ≤ b) : «prefix» w a ≤ «prefix» w b := by
  unfold «prefix»
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private theorem cyclicPrefix_10_sub (w : Word) (total : ∑ i : Fin 10, steps w i = 18)
    (a b : Fin 10) (hab : a.val < b.val) :
    cyclicPrefix w b (10 - (b.val - a.val)) = «prefix» w a.val + 18 ∧
    cyclicPrefix w b (10 - (b.val - a.val) + 1) = «prefix» w (a.val + 1) + 18 := by
  have h10 : «prefix» w 10 = 18 := prefix_ten w total
  have hshift : ∀ k : Nat, «prefix» w (10 + k) = «prefix» w k + 18 := fun k => by
    rw [prefix_add_split, h10, Nat.add_comm]
    congr 1; unfold «prefix»
    apply Finset.sum_congr rfl; intro r _
    congr 1; apply Fin.ext; simp [Fin.ofNat]
  constructor
  · rw [cyclicPrefix_add_split, show b.val + (10 - (b.val - a.val)) = 10 + a.val by omega, hshift]
  · rw [cyclicPrefix_add_split, show b.val + (10 - (b.val - a.val) + 1) = 10 + (a.val + 1) by omega, hshift]

include hb hm actual in
private theorem pair_impossible (a b : Fin 10) (hab : a.val < b.val) (path : Route)
    (hstart : routeFirst path = shell a) (hend : routeLast path = shell b)
    (fs₁ : Finset Tri) (pay₁ : Fin (path.n - 2) → Tri)
    (hc1 : checkCore C b (10 - (b.val - a.val)) (innerRods path) fs₁ pay₁ = true)
    (fs₂ : Finset Tri) (pay₂ : Fin (path.rev.n - 2) → Tri)
    (hc2 : checkCore C a (b.val - a.val) (innerRods path.rev) fs₂ pay₂ = true) :
    let mask := forbiddenMask path.n (b.val - a.val) fs₁.card fs₂.card
    mask.testBit («prefix» W b.val - «prefix» W (a.val + 1)) = false ∧
    mask.testBit («prefix» W (b.val + 1) - «prefix» W a.val) = false := by
  have total : ∑ i : Fin 10, steps W i = 18 :=
    DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedMesh.sum_of_few M T hb T.ears_max
  set diff := b.val - a.val
  have hdiff1 : 1 ≤ diff := by omega
  have hdiff9 : diff ≤ 9 := by omega
  have hrem1 : 1 ≤ 10 - diff := by omega
  have hrem9 : 10 - diff ≤ 9 := by omega
  have hba : b + (Fin.ofNat 10 (10 - diff)) = a := by
    apply Fin.ext; simp only [Fin.val_add, Fin.ofNat, diff]
    have h10 : b.val + (10 - (b.val - a.val)) % 10 = 10 + a.val := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [h10, Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]
  have hab_fin : a + Fin.ofNat 10 diff = b := by
    apply Fin.ext; simp only [Fin.val_add, Fin.ofNat, diff]
    rw [Nat.mod_eq_of_lt (by omega : b.val - a.val < 10), show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt b.isLt]
  have hrev_start : routeFirst path.rev = shell b := by
    cases path <;> simpa [Route.rev, routeFirst, routeLast] using hend
  have hrev_end : routeLast path.rev = shell a := by
    cases path <;> simpa [Route.rev, routeFirst, routeLast] using hstart
  have hcp := cyclicPrefix_10_sub W total a b hab
  have hcp_a0 : cyclicPrefix W a 0 = «prefix» W a.val := by simp [cyclicPrefix]
  have hcp_a1 : cyclicPrefix W a 1 = «prefix» W (a.val + 1) := by
    rw [cyclicPrefix_add_split]
  have hcp_ad : cyclicPrefix W a diff = «prefix» W b.val := by
    rw [cyclicPrefix_add_split, show a.val + diff = b.val by omega]
  have hcp_ad1 : cyclicPrefix W a (diff + 1) = «prefix» W (b.val + 1) := by
    rw [cyclicPrefix_add_split, show a.val + (diff + 1) = b.val + 1 by omega]
  have hcp_b0 : cyclicPrefix W b 0 = «prefix» W b.val := by simp [cyclicPrefix]
  have hcp_b1 : cyclicPrefix W b 1 = «prefix» W (b.val + 1) := by
    rw [cyclicPrefix_add_split]
  have hmono_a1_b : «prefix» W (a.val + 1) ≤ «prefix» W b.val := prefix_mono_le W (by omega)
  have hmono_a_b1 : «prefix» W a.val ≤ «prefix» W (b.val + 1) := prefix_mono_le W (by omega)
  have h10 : «prefix» W 10 = 18 := prefix_ten W total
  have hle18_b : «prefix» W b.val ≤ 18 := (prefix_mono_le W (by omega : b.val ≤ 10)).trans h10.le
  have hle18_b1 : «prefix» W (b.val + 1) ≤ 18 := (prefix_mono_le W (by omega : b.val + 1 ≤ 10)).trans h10.le
  constructor
  · apply Bool.eq_false_iff.mpr; intro hbit
    set m := «prefix» W b.val - «prefix» W (a.val + 1)
    obtain ⟨hm0, hm18, hw1, hw2⟩ := forbiddenMask_spec path.n diff fs₁.card fs₂.card m hbit
    set j : Fin 17 := Fin.ofNat 17 (m - 1)
    have hjval : j.val + 1 = m := by
      simp only [j, Fin.ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hoppval : (TenSeparatorScan.opposite j).val + 1 = 18 - m := by
      simp only [TenSeparatorScan.opposite]; omega
    set base := «prefix» W (a.val + 1)
    -- Side 1: core1 (b, 10-diff, path) + sector_B (b, 10-diff)
    obtain ⟨f₁, f₂, hmf₁, ha₁, hb₁, hmf₂, ha₂, hb₂, hsec1⟩ :=
      sector_B_ineq M T hb hm C actual total b (10 - diff) hrem1 hrem9
    have hturn1 : Real.pi < arcTurn D (J base) 0 m := by
      rw [← hjval]
      apply side_turn_of_core M T hb hm C actual b (10 - diff) hrem1 hrem9 path fs₁ pay₁ hc1
        (by rw [hba]; exact hstart) hend base j (cyclicPrefix W b 0) (cyclicPrefix W b (10 - diff + 1))
        (by rw [hcp_b0, hjval]; congr 1; omega)
        (by rw [hcp.2, own_add_18])
        (by rw [hcp_b0, hcp.2, hjval]; omega)
        f₁ f₂ hmf₁ ha₁ hb₁ hmf₂ ha₂ hb₂ hsec1 (by simpa only [hjval] using hw1)
    -- Side 2: core2 (a, diff, path.rev) + sector_A (a, diff)
    obtain ⟨g₁, g₂, hmg₁, hag₁, hbg₁, hmg₂, hag₂, hbg₂, hsec2⟩ :=
      sector_A_ineq M T hb hm C actual total a diff hdiff1 hdiff9
    have hturn2 : Real.pi < arcTurn D (J (base + m)) 0 (18 - m) := by
      rw [← hoppval]
      apply side_turn_of_core M T hb hm C actual a diff hdiff1 hdiff9 path.rev fs₂ pay₂ hc2
        (by rw [hab_fin]; exact hrev_start) hrev_end (base + m) (TenSeparatorScan.opposite j)
        (cyclicPrefix W a 1) (cyclicPrefix W a diff)
        (by rw [hcp_a1, hoppval, show base + m + (18 - m) = base + 18 by omega, own_add_18])
        (by rw [hcp_ad]; congr 1; omega)
        (by rw [hcp_a1, hcp_ad, hoppval]; omega)
        g₁ g₂ hmg₁ hag₁ hbg₁ hmg₂ hag₂ hbg₂ hsec2
        (by rw [route_rev_n, hoppval, show 18 - (18 - m) = m by omega]; exact hw2)
    have htot := DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.total M T hb base m (18 - m) (by omega)
    have hback : arcTurn D (J (base + m)) 0 (18 - m) = arcTurn D (J base) m (18 - m) := by
      simp only [arcTurn, zero_add, DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.shift M T, Nat.add_assoc]
    rw [hback] at hturn2
    linarith only [hturn1, hturn2, htot]
  · apply Bool.eq_false_iff.mpr; intro hbit
    set m := «prefix» W (b.val + 1) - «prefix» W a.val
    obtain ⟨hm0, hm18, hw1, hw2⟩ := forbiddenMask_spec path.n diff fs₁.card fs₂.card m hbit
    set j : Fin 17 := Fin.ofNat 17 (m - 1)
    have hjval : j.val + 1 = m := by
      simp only [j, Fin.ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hoppval : (TenSeparatorScan.opposite j).val + 1 = 18 - m := by
      simp only [TenSeparatorScan.opposite]; omega
    set base := «prefix» W a.val
    -- Side 1: core1 (b, 10-diff, path) + sector_A (b, 10-diff)
    obtain ⟨f₁, f₂, hmf₁, ha₁, hb₁, hmf₂, ha₂, hb₂, hsec1⟩ :=
      sector_A_ineq M T hb hm C actual total b (10 - diff) hrem1 hrem9
    have hturn1 : Real.pi < arcTurn D (J base) 0 m := by
      rw [← hjval]
      apply side_turn_of_core M T hb hm C actual b (10 - diff) hrem1 hrem9 path fs₁ pay₁ hc1
        (by rw [hba]; exact hstart) hend base j (cyclicPrefix W b 1) (cyclicPrefix W b (10 - diff))
        (by rw [hcp_b1, hjval]; congr 1; omega)
        (by rw [hcp.1, own_add_18])
        (by rw [hcp_b1, hcp.1, hjval]; omega)
        f₁ f₂ hmf₁ ha₁ hb₁ hmf₂ ha₂ hb₂ hsec1 (by simpa only [hjval] using hw1)
    -- Side 2: core2 (a, diff, path.rev) + sector_B (a, diff)
    obtain ⟨g₁, g₂, hmg₁, hag₁, hbg₁, hmg₂, hag₂, hbg₂, hsec2⟩ :=
      sector_B_ineq M T hb hm C actual total a diff hdiff1 hdiff9
    have hturn2 : Real.pi < arcTurn D (J (base + m)) 0 (18 - m) := by
      rw [← hoppval]
      apply side_turn_of_core M T hb hm C actual a diff hdiff1 hdiff9 path.rev fs₂ pay₂ hc2
        (by rw [hab_fin]; exact hrev_start) hrev_end (base + m) (TenSeparatorScan.opposite j)
        (cyclicPrefix W a 0) (cyclicPrefix W a (diff + 1))
        (by rw [hcp_a0, hoppval, show base + m + (18 - m) = base + 18 by omega, own_add_18])
        (by rw [hcp_ad1]; congr 1; omega)
        (by rw [hcp_a0, hcp_ad1, hoppval]; omega)
        g₁ g₂ hmg₁ hag₁ hbg₁ hmg₂ hag₂ hbg₂ hsec2
        (by rw [route_rev_n, hoppval, show 18 - (18 - m) = m by omega]; exact hw2)
    have htot := DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.total M T hb base m (18 - m) (by omega)
    have hback : arcTurn D (J (base + m)) 0 (18 - m) = arcTurn D (J base) m (18 - m) := by
      simp only [arcTurn, zero_add, DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.shift M T, Nat.add_assoc]
    rw [hback] at hturn2
    linarith only [hturn1, hturn2, htot]

include hb hm actual in
theorem fastRules_physical (r : FastRule) (hr : r ∈ fastRules C) :
    r.a < r.b ∧ r.b < 10 ∧
    r.mask.testBit («prefix» W r.b - «prefix» W (r.a + 1)) = false ∧
    r.mask.testBit («prefix» W (r.b + 1) - «prefix» W r.a) = false := by
  unfold fastRules at hr
  obtain ⟨a, _, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨b, _, hr⟩ := List.mem_flatMap.mp hr
  by_cases hab : a.val < b.val
  · rw [ite_eq_left hab] at hr
    obtain ⟨path, hpath, hfilt⟩ := List.mem_filterMap.mp hr
    have hends : routeFirst path = shell a ∧ routeLast path = shell b := by
      rcases List.mem_append.mp hpath with h1 | h2
      · by_cases hempty : (neighbors (joins C) (shell a) (shell b)).isEmpty = true
        · rw [ite_eq_left hempty] at h1; simp at h1
        · rw [ite_eq_right hempty] at h1; simp only [List.mem_singleton] at h1; subst h1; exact ⟨rfl, rfl⟩
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h2; exact ⟨rfl, rfl⟩
    cases h1 : coreCandidates C (joins C) b (10 - (b.val - a.val)) path with
    | none => rw [h1] at hfilt; simp at hfilt
    | some c1 =>
      cases h2 : coreCandidates C (joins C) a (b.val - a.val) path.rev with
      | none => rw [h1, h2] at hfilt; simp at hfilt
      | some c2 =>
        rw [h1, h2] at hfilt
        dsimp only at hfilt
        by_cases hzero : (forbiddenMask path.n (b.val - a.val) c1 c2 == 0) = true
        · rw [ite_eq_left hzero] at hfilt; simp at hfilt
        · rw [ite_eq_right hzero] at hfilt
          have hr_eq := Option.some.inj hfilt
          subst hr_eq
          obtain ⟨fs₁, pay₁, hc1, hcard1⟩ := coreCandidates_spec C (joins C) b (10 - (b.val - a.val)) path h1
          obtain ⟨fs₂, pay₂, hc2, hcard2⟩ := coreCandidates_spec C (joins C) a (b.val - a.val) path.rev h2
          subst hcard1; subst hcard2
          have hp := pair_impossible M T hb hm C actual a b hab path hends.1 hends.2 fs₁ pay₁ hc1 fs₂ pay₂ hc2
          exact ⟨hab, b.isLt, hp.1, hp.2⟩
  · rw [ite_eq_right hab] at hr; simp at hr

include hb hm actual in
theorem hitsFast_physical : hitsFast W (fastRules C) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  unfold hitsFast at h
  obtain ⟨r, hr, hit⟩ := List.any_eq_true.mp h
  obtain ⟨hab, hb10, hm1, hm2⟩ := fastRules_physical M T hb hm C actual r hr
  have hget : ∀ k, k < 11 → (Array.ofFn fun i : Fin 11 => «prefix» W i.val).getD k 0 = «prefix» W k := fun k hk => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hk, Option.getD_some]
  dsimp only at hit
  rw [hget r.b (by omega), hget (r.a + 1) (by omega), hget (r.b + 1) (by omega), hget r.a (by omega),
    hm1, hm2] at hit
  simp at hit

end
end DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorFast
