module

public import DiskCovering.N25.Lower.Classification.BoundarySteps
public import DiskCovering.N25.Lower.B16.Wheel.Ordered
public import DiskCovering.N25.Lower.B15.K9.Exterior.WindowScale
public import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.Exact.Root.IntegerDifferenceClosure

@[expose] public section

/-! Sparse paths use the original shell, spoke and support neighbours. All
sixteen switches keep their actual physical names, before any word is
canonicalized. The same difference bounds may be reused by an energy proof. -/

namespace DiskCovering.N25.Lower.B16.Wheel.Paths
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open Exact.Root.IntegerDifferenceClosure

abbrev Node := Fin 16 ⊕ Fin 9
abbrev Supports := Fin 8 → Fin 16

def owner (u : Fin 16) : Fin 25 := ⟨u.val,by have := u.isLt; omega⟩

def decode (i : Fin 25) : Node :=
  if h : i.val<16 then Sum.inl ⟨i.val,h⟩ else Sum.inr ⟨i.val-16,by have := i.isLt; omega⟩

theorem decode_owner (i : Fin 16) : decode (owner i)=Sum.inl i := by
  simp [decode,owner,i.isLt]

def next (i : Fin 16) : Fin 16 := ⟨(i.val+1)%16,by omega⟩

def spoke (s : Supports) (a : Fin 16) (v : Fin 9) : Bool :=
  if h : v.val<8 then decide (a=s ⟨v.val,h⟩ ∨ a=s (previousShell ⟨v.val,h⟩)) else false

def edge (s : Supports) : Node → Node → Bool
  | .inl a,.inl b => decide (next a=b ∨ next b=a)
  | .inl a,.inr b => spoke s a b
  | .inr a,.inl b => spoke s b a
  | .inr a,.inr b => decide (Classification.B16CoreModel.rimEdge a b ∨ (a=8 ∧ b.val<8) ∨ (b=8 ∧ a.val<8))

def walk (s : Supports) : Nat → Exact.Certificate.FiniteTable.FiniteMatrix Bool 25 25
  | 0 => Exact.Certificate.FiniteTable.materialize fun i j => decide (i=j)
  | k+1 =>
    let before := walk s k
    Exact.Certificate.FiniteTable.materialize fun i j => before.get i j || Finset.univ.checkAny
      (fun v : Fin 25 => edge s (decode i) (decode v) && before.get v j)

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)

noncomputable def site : Node → Fin C.m
  | .inl u => C.boundary.owner (index16 C hB u)
  | .inr v => Classification.B16CoreActual.label C C.centralBoundary hB v

private theorem nextIndex (u : Fin 16) :
    index16 C hB (next u)=C.boundary.next (index16 C hB u) := by
  apply Fin.ext
  change (u.val + 1) % 16 = (u.val + 1) % C.boundary.count
  rw [hB]

private theorem owner_adj (u : Fin 16) :
    VoronoiAdjacent C.center (site C hB (.inl u)) (site C hB (.inl (next u))) := by
  change VoronoiAdjacent C.center (C.boundary.owner (index16 C hB u)) (C.boundary.owner (index16 C hB (next u)))
  rw [nextIndex]
  exact C.boundary_step_adjacent _

private theorem spoke_adj (a : Fin 16) (b : Fin 9) (h : spoke (support C hB) a b=true) :
    VoronoiAdjacent C.center (site C hB (.inl a)) (site C hB (.inr b)) := by
  by_cases hb : b.val<8
  · let i : Fin 8 := ⟨b.val,hb⟩
    have eqb : b=Classification.B16CoreModel.shellVertex i := Fin.ext rfl
    have side : a=support C hB i ∨ a=support C hB (previousShell i) := by
      simpa only [spoke,dite_eq_left hb,decide_eq_true_eq,i] using h
    change VoronoiAdjacent C.center (C.boundary.owner (index16 C hB a))
      (Classification.B16CoreActual.label C C.centralBoundary hB b)
    rw [eqb,Classification.B16CoreActual.label_shell]
    change VoronoiAdjacent C.center (C.boundary.owner (index16 C hB a))
      (C.centralBoundary.vertex (sourceIndex C hB i))
    rcases side with rfl | rfl
    · change VoronoiAdjacent C.center (C.boundary.owner (C.centralSupporter C.centralBoundary (sourceIndex C hB i))) _
      rw [C.centralSupporter_owner]
      exact C.central_support_left_adj _ _
    · let j := sourceIndex C hB (previousShell i)
      change VoronoiAdjacent C.center (C.boundary.owner (C.centralSupporter C.centralBoundary j)) _
      rw [C.centralSupporter_owner]
      have eqn : finRotate C.centralBoundary.size j=sourceIndex C hB i := by
        apply Fin.ext
        simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,j,sourceIndex,previousShell,
          Fin.val_cast,Classification.B16CoreActual.boundary_size C C.centralBoundary hB]
        have := i.isLt
        omega
      rw [←eqn]
      exact C.central_support_right_adj _ _
  · simp [spoke,hb] at h

theorem edge_adj (P : CatalogPlacement C hB) (hw : P.row=21) (a b : Node)
    (e : edge (support C hB) a b=true) : VoronoiAdjacent C.center (site C hB a) (site C hB b) := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      rcases (of_decide_eq_true e : next a=b ∨ next b=a) with refr | refr
      · rw [←refr]
        exact owner_adj C hB a
      · rw [←refr]
        exact (owner_adj C hB b).symm
    | inr b => exact spoke_adj C hB a b e
  | inr a =>
    cases b with
    | inl b => exact (spoke_adj C hB b a e).symm
    | inr b => exact (Classification.B16CoreActual.actual_wheel_adjacency C C.centralBoundary hB
        (wheel_neighbors C hB P hw) a b).mpr (of_decide_eq_true e)

noncomputable def center (i : Fin 25) : Point := C.center (site C hB (decode i))

theorem walk_sound (P : CatalogPlacement C hB) (hw : P.row=21) (k : Nat)
    (i j : Fin 25) (ok : (walk (support C hB) k).get i j=true) :
    length (vsub (center C hB i) (center C hB j))≤2*(k:ℝ)*ρ := by
  induction k generalizing i j with
  | zero =>
    rw [walk,Exact.Certificate.FiniteTable.materialize_get] at ok
    obtain rfl : i=j := of_decide_eq_true ok
    simp [length,vsub,sqNorm]
  | succ k ih =>
    rw [walk,Exact.Certificate.FiniteTable.materialize_get] at ok
    rcases Bool.or_eq_true_iff.mp ok with earlier | more
    · have upper := ih i j earlier
      push_cast
      linarith only [upper,C.cover.1]
    · obtain ⟨v,_,hp⟩ := (Finset.checkAny_eq_true _ _).mp more
      have cast := Bool.and_eq_true_iff.mp hp
      have first := DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length C.cover (edge_adj C hB P hw _ _ cast.1)
      change length (vsub (center C hB i) (center C hB v))≤2*ρ at first
      have last := ih v j cast.2
      have tri := length_vsub_triangle (center C hB i) (center C hB v) (center C hB j)
      push_cast
      nlinarith only [first,last,tri]

def endpoint (i : Fin 16) (b : Bool) : Fin 25 := owner (if b then next i else i)

def joins (M : Exact.Certificate.FiniteTable.FiniteMatrix Bool 25 25) (i j : Fin 16) : Bool :=
  [false,true].any (fun a => [false,true].any (fun b => M.get (endpoint i a) (endpoint j b)))

private theorem switch_rod (i : Fin 16) (b : Bool) :
    length (vsub (C.boundary.switch (index16 C hB i)) (center C hB (endpoint i b)))≤ρ := by
  have rods := (DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover (index16 C hB i)
  cases b
  · simpa only [endpoint,center,decode_owner,site,Bool.false_eq_true,ite_false] using
      DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le C.cover.1 rods.1
  · simpa only [endpoint,center,decode_owner,site,ite_true,nextIndex] using
      DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le C.cover.1 rods.2

theorem chord_bound (P : CatalogPlacement C hB) (hw : P.row=21) (k : Fin 4) (a b : Fin 16)
    (ok : joins (walk (support C hB) k.val) a b=true) :
    length (vsub (C.boundary.switch (index16 C hB a)) (C.boundary.switch (index16 C hB b)))≤
      2*((k.val+1:Nat):ℝ)*ρ := by
  obtain ⟨l,_,hl⟩ := List.any_eq_true.mp ok
  obtain ⟨r,_,h⟩ := List.any_eq_true.mp hl
  let x := C.boundary.switch (index16 C hB a)
  let y := C.boundary.switch (index16 C hB b)
  let u := center C hB (endpoint a l)
  let v := center C hB (endpoint b r)
  have left : length (vsub x u)≤ρ := switch_rod C hB a l
  have right : length (vsub y v)≤ρ := switch_rod C hB b r
  have mid : length (vsub u v)≤2*(k.val:ℝ)*ρ := walk_sound C hB P hw _ _ _ h
  have first := length_vsub_triangle x u y
  have second := length_vsub_triangle u v y
  rw [length_vsub_swap v y] at second
  push_cast
  nlinarith only [left,right,mid,first,second]

abbrev scale : Int := B15.K9.Exterior.NineExterior.WindowReplay.scale
abbrev ticks := B15.K9.Exterior.NineExterior.WindowReplay.ticks
abbrev M := Exact.Certificate.FiniteTable.FiniteMatrix Int 16 16
abbrev K := Exact.Certificate.FiniteTable.FiniteMatrix (Option (Fin 4)) 16 16

def shortest (s : Supports) : K :=
  let table := Vector.ofFn fun k : Fin 4 => walk s k.val
  Exact.Certificate.FiniteTable.materialize fun i j => (List.finRange 4).find? (fun k => joins (table.get k) i j)

theorem shortest_sound (s : Supports) (i j : Fin 16) (k : Fin 4) (h : (shortest s).get i j=some k) :
    joins (walk s k.val) i j=true := by
  rw [shortest,Exact.Certificate.FiniteTable.materialize_get] at h
  have hg := List.find?_some h
  simpa only [Exact.Certificate.FiniteTable.vector_get_ofFn] using hg

noncomputable def angle (i : Fin 16) : ℝ :=
  (scale:ℝ)*C.boundary.turns (index16 C hB i).succ

def seam (a b : Fin 16) : Int := if a.val≤b.val then 0 else scale

theorem convert_turn (a b : Fin 16) : angle C hB b-angle C hB a=
    (scale:ℝ)*B15.K9.Exterior.NineExterior.SwitchPaths.turn C (index16 C hB a) (index16 C hB b)-(seam a b:ℝ) := by
  dsimp only [angle,B15.K9.Exterior.NineExterior.SwitchPaths.turn,seam]
  have ha : (index16 C hB a).val = a.val := rfl
  have hb : (index16 C hB b).val = b.val := rfl
  rw [ha, hb]
  split_ifs <;> push_cast <;> ring

theorem short_or_long (P : CatalogPlacement C hB) (hw : P.row=21) (a b : Fin 16)
    (ab : a.val<b.val) (k : Fin 4) (h : (shortest (support C hB)).get a b=some k) :
    angle C hB b-angle C hB a<(ticks k:ℝ) ∨
      ((scale-ticks k:Int):ℝ)<angle C hB b-angle C hB a := by
  let i := index16 C hB a
  let j := index16 C hB b
  have hg := B15.K9.Exterior.NineExterior.SwitchPaths.angular_gap C k i j (B15.K9.Exterior.NineExterior.SwitchPaths.turn_cos C i j)
    (chord_bound C hB P hw k a b (shortest_sound _ _ _ _ h))
  have realSum := convert_turn C hB a b
  rw [seam,ite_eq_left ab.le,Int.cast_zero,sub_zero] at realSum
  rw [realSum,B15.K9.Exterior.NineExterior.WindowReplay.ticks_eq,Int.cast_sub,B15.K9.Exterior.NineExterior.WindowReplay.ticks_eq]
  rcases hg with l|r
  · exact Or.inl (mul_lt_mul_of_pos_left l (by norm_num [scale,B15.K9.Exterior.NineExterior.WindowReplay.scale]))
  · right
    have price := mul_lt_mul_of_pos_left r (show 0<(scale:ℝ) by norm_num [scale,B15.K9.Exterior.NineExterior.WindowReplay.scale])
    linarith only [price]

end DiskCovering.N25.Lower.B16.Wheel.Paths
