module

public import DiskCovering.N29.Lower.B15.K11.OrbitData
public import DiskCovering.N29.Lower.B15.K11.RingPlacement
public import DiskCovering.N29.Lower.B15.Bridge.WordMirror
meta import DiskCovering.N29.Lower.B15.K11.OrbitData
meta import DiskCovering.N29.Lower.B15.K11.RingPlacement

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Exception425
open Geometry.Basic (cross)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)

open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open Bridge.Classification.FifteenBridgeTrace.RunBook (Ordered)
open scoped Classical BigOperators
noncomputable section

abbrev Vertex := Fin 29
abbrev Shell := Fin 11
abbrev Owner := Fin 15

def owner (i : Owner) : Vertex := ⟨14+i.val, by omega⟩
def shell (j : Shell) : Vertex := ⟨j.val, by omega⟩

def vertices (id : Fin 8) (j : Fin 41) : Finset Vertex :=
  let n := (triangles.getD (41*id.val+j.val) 0).toNat
  {⟨n%29,by omega⟩, ⟨n/29%29,by omega⟩, ⟨n/841%29,by omega⟩}

def reverseAt {k : Nat} [NeZero k] (f : Bool) (a i : Fin k) : Fin k :=
  if f then a-i else i

def pullback (f : Bool) (x : Vertex) : Vertex :=
  if h : x.val<11 then shell (reverseAt f 7 ⟨x.val,h⟩)
  else if x.val<14 then x
  else owner (reverseAt f 10 ⟨x.val-14,by omega⟩)

def hand (f : Bool) (i : Owner) : Owner := reverseAt f 9 i
def source (id : Fin 8) : Fin 8 := sourceOf.get (orbitOf.get id)
def flip (id : Fin 8) : Bool := reflected.get id

theorem matching_faces : ∀ (id : Fin 8) (j : Fin 41), ∃ k : Fin 41,
    (vertices (source id) j).image (pullback (flip id)) = vertices id k := by native_decide

private theorem labels : (∀ (f : Bool) (j : Shell), pullback f (shell j) = shell (reverseAt f 7 j)) ∧
    (∀ (f : Bool) (j : Owner), pullback f (owner j) = owner (reverseAt f 10 j)) ∧
    (∀ (f : Bool) (j : Owner), reverseAt f 10 j = (if f then hand f j+1 else hand f j) ∧
      reverseAt f 10 (j+1) = (if f then hand f j else hand f j+1)) := by decide

def twiceArea {k : Nat} [NeZero k] (p : Fin k → Point) := ∑ i, cross (p i) (p (i+1))

private theorem reverse_area {k : Nat} [NeZero k] (a : Fin k) (f : Bool) (p : Fin k → Point) :
    twiceArea (fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (p (reverseAt f a i))) = twiceArea p := by
  cases f with
  | false => rfl
  | true =>
    let e := DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.spin (a-1) true
    have z (i : Fin k) : a-(i+1) = e i := by simp [e,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.spin]; abel
    have y (i : Fin k) : a-i = e i+1 := by simp [e,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.spin]; abel
    have swap (u v : Point) : cross (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient true u) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient true v) = cross v u := by
      simp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,cross]; ring
    unfold twiceArea
    calc
      _ = ∑ i, cross (p (e i)) (p (e i+1)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [reverseAt,ite_true,swap,z i,y i]
      _ = _ := e.sum_comp (fun i => cross (p i) (p (i+1)))

/-- All 41 original faces retain common witnesses. Each of the 15 true
handover points is at the same distance from its adjacent two owners. -/
structure Placed (id : Fin 8) (r : ℝ) where
  center : Vertex → Point
  anchor : Owner → Point
  angle : Owner → ℝ
  ordered : Ordered anchor angle
  seam : ∀ i, sqDist (center (owner i)) (anchor i) = sqDist (center (owner (i+1))) (anchor i) ∧
    sqDist (center (owner i)) (anchor i) ≤ r^2
  face : ∀ j, ∃ w, ∀ x ∈ vertices id j, sqDist (center x) w ≤ r^2

/-- Give the three representative proofs the actual transformed points and both signed
area budgets, including direction reversal on the shell and on the owner polygon. -/
theorem transport {id : Fin 8} {r : ℝ} (U : Placed id r) :
    ∃ V : Placed (source id) r,
      (∀ x, V.center x = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip id) (U.center (pullback (flip id) x))) ∧
      (∀ i, V.anchor i = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip id) (U.anchor (hand (flip id) i))) ∧
      twiceArea (V.center ∘ shell) = twiceArea (U.center ∘ shell) ∧
      twiceArea (V.center ∘ owner) = twiceArea (U.center ∘ owner) := by
  let f := flip id
  let c := fun x => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (U.center (pullback f x))
  let q := fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (U.anchor (hand f i))
  let start : Owner := if f then 10 else 0
  obtain ⟨v,hv⟩ := Bridge.Classification.FifteenBridgeTrace.RunBook.ordering f _ _ (Bridge.Classification.FifteenBridgeTrace.RunBook.shift U.ordered start)
  have offsets : ∀ i, start+Bridge.Classification.FifteenBridgeTrace.RunBook.turnHand f i = hand f i :=
    (by decide : ∀ (b : Bool) (i : Owner), (if b then 10 else 0)+Bridge.Classification.FifteenBridgeTrace.RunBook.turnHand b i = hand b i) f
  have oq : Ordered q v := by simpa only [offsets,q] using hv
  refine ⟨⟨c,q,v,oq,?_,?_⟩,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro i
    simp only [c,q,labels.2.1,dist_orient,(labels.2.2 f i).1,(labels.2.2 f i).2]
    cases f
    · exact U.seam (hand false i)
    · have h := U.seam (hand true i)
      exact ⟨h.1.symm,h.1 ▸ h.2⟩
  · intro j
    obtain ⟨k,hk⟩ := matching_faces id j
    obtain ⟨w,hw⟩ := U.face k
    refine ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f w,fun x hx => ?_⟩
    dsimp only [c]
    rw [dist_orient]
    exact hw _ (hk ▸ Finset.mem_image_of_mem (pullback (flip id)) hx)
  · simpa only [Function.comp_def,c,labels.1] using reverse_area 7 f (U.center ∘ shell)
  · simpa only [Function.comp_def,c,labels.2.1] using reverse_area 10 f (U.center ∘ owner)

/-- Project the true shell and owner vertices onto the normalized ring. Values
on the three deep vertices are supplied by the original central placement. -/
def annularSite (x : Vertex) : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Site := if h : x.val < 11 then DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside ⟨x.val,h⟩
  else DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside ⟨(x.val-14)%15,by omega⟩

def centerAt {r : ℝ} (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt 425) r) (z : Fin 3 → Point) (x : Vertex) :=
  if 11 ≤ x.val ∧ x.val < 14 then z ⟨(x.val-11)%3,by omega⟩ else U.center (annularSite x)

private theorem original_faces : ∀ (i : Fin 8) (j : Fin 41),
    (∀ x ∈ vertices i j, x.val < 14) ∨
      ((∀ x ∈ vertices i j, ¬ (11 ≤ x.val ∧ x.val < 14)) ∧
       (vertices i j).image annularSite ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.centers (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt 425)) := by native_decide

def MatchingCore {r : ℝ} (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt 425) r) (id : Fin 8) (z : Fin 3 → Point) : Prop :=
  ∀ j, (∀ x ∈ vertices id j, x.val < 14) →
    ∃ w, ∀ x ∈ vertices id j, sqDist (centerAt U z x) w ≤ r^2

theorem from_ring {r : ℝ} (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt 425) r) (id : Fin 8) (z : Fin 3 → Point)
    (core : MatchingCore U id z) : ∃ V : Placed (source id) r,
      (∀ x, V.center x = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip id) (centerAt U z (pullback (flip id) x))) ∧
      (∀ j, V.anchor j = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip id) (U.anchor (hand (flip id) j))) := by
  have owners (j : Owner) : centerAt U z (owner j) = U.center (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside j) := by
    have h : (¬ (11 ≤ (owner j).val ∧ (owner j).val<14)) ∧ annularSite (owner j)=DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside j :=
      (by decide : ∀ j : Owner, (¬ (11 ≤ (owner j).val ∧ (owner j).val<14)) ∧ annularSite (owner j)=DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside j) j
    simp only [centerAt,ite_eq_right h.1,h.2]
  let W : Placed id r := {
    center := centerAt U z
    anchor := U.anchor
    angle := U.angle
    ordered := U.order
    seam := fun i => by simpa only [owners] using And.intro (U.tied i) (U.seam i).1
    face := fun j => by
      rcases original_faces id j with inner | ⟨outer,hit⟩
      · exact core j inner
      · obtain ⟨w,legs⟩ := U.face _ hit
        exact ⟨w,fun x hx => by
          simp only [centerAt,ite_eq_right (outer x hx)]
          exact legs _ (Finset.mem_image_of_mem annularSite hx)⟩ }
  obtain ⟨V,c,q,_,_⟩ := transport W
  exact ⟨V,c,q⟩

theorem all_of_three {r : ℝ} (exclude : ∀ j : Fin 3, ¬Nonempty (Placed (sourceOf.get j) r)) :
    ∀ i : Fin 8, ¬Nonempty (Placed i r) := by
  rintro i ⟨U⟩
  obtain ⟨V,_⟩ := transport U
  exact exclude (orbitOf.get i) ⟨V⟩

end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Exception425
