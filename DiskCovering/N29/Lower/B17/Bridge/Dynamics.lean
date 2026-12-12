module

public import DiskCovering.N29.Lower.B17.Bridge.Paths

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics
open Geometry.Basic (length)
open Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped BigOperators

abbrev Cell := Fin 100
structure Tables where
  step : Bool→Cell→Cell→ℤ
  jump : Cell→Cell→ℤ
  layer : Fin 9→Fin 3→Cell→ℤ

def count (b : Bool) : ℕ := if b then 1 else 0

def initial (A : Tables) := decide (∀ i : Cell,A.layer 0 0 i≤0)
def movement (A : Tables) := decide (∀ (h : Fin 8) (e : Fin 3) (cut : Bool) (i j : Cell),
  ∀ u : Fin 3,u.val=e.val+count cut → A.layer ⟨h.val+1,by omega⟩ u i≤A.step cut i j+A.layer h.castSucc e j)

def threshold : ℤ := -295115600

def closure (A : Tables) (t : Fin 6) (ears : Fin 3) :=
  let len := 17-t.val-ears.val
  decide (∀ (l r : Fin 9),l.val=len/2 → r.val=(len+1)/2 →
    ∀ (e f : Fin 3),e.val+f.val=ears.val → ∀ i j : Cell,
      threshold≤A.jump i j+A.layer l e i+A.layer r f j)

def validate (A : Tables) (t : Fin 6) (ears : Fin 3) := (initial A && movement A) && closure A t ears

/-- A leg can be traversed in either order, while its original face cost stays
at its original start label. No symmetry assumption on the integer data. -/
def src (S : Finset Slot) (reverse : Bool) (i : Slot) := if reverse then K11.Classification.SeventeenEleven.Ear.Many.next S i else i
def dst (S : Finset Slot) (reverse : Bool) (i : Slot) := if reverse then i else K11.Classification.SeventeenEleven.Ear.Many.next S i

def follows (S : Finset Slot) (reverse : Bool) (start : Slot) : List Slot→Bool
  | [] => true
  | i::v => decide (start=src S reverse i) && follows S reverse (dst S reverse i) v

def ears (S : Finset Slot) : List Slot→ℕ
  | [] => 0
  | i::v => ears S v+count (decide (i∈S))

def total (f : Slot→ℝ) : List Slot→ℝ
  | [] => 0
  | i::v => f i+total f v

theorem route_sound (A : Tables) (a0 : initial A=true) (h : movement A=true)
    (S : Finset Slot) (cell : Slot→Cell) (price : Slot→ℝ) (rev : Bool)
    (start : Slot) (v : List Slot) (ray : follows S rev start v=true) (len : v.length<9) (small : ears S v<3)
    (leg : ∀ i∈v,(A.step (decide (i∈S)) (cell (src S rev i)) (cell (dst S rev i)):ℝ)≤10000000*price i) :
    (A.layer ⟨v.length,len⟩ ⟨ears S v,small⟩ (cell start):ℝ)≤10000000*total price v := by
  induction v generalizing start with
  | nil =>
    change (A.layer 0 0 (cell start):ℝ)≤10000000*0
    rw [mul_zero]
    unfold initial at a0
    have base := (of_decide_eq_true a0) (cell start)
    exact_mod_cast base
  | cons i v ih =>
    let b := decide (i∈S)
    simp only [follows] at ray
    have go := Bool.and_eq_true_iff.mp ray
    have same : start=src S rev i := of_decide_eq_true go.1
    have n : v.length<8 := by simp only [List.length_cons] at len;omega
    have k : ears S v<3 := by change ears S v+count b<3 at small;omega
    have sub := ih (dst S rev i) go.2 (by omega) k (fun j jm => leg j (List.mem_cons_of_mem _ jm))
    have cost := leg i (List.mem_cons_self)
    unfold movement at h
    have step := (of_decide_eq_true h) (⟨v.length,n⟩:Fin 8) (⟨ears S v,k⟩:Fin 3) b
      (cell (src S rev i)) (cell (dst S rev i)) ⟨ears S (i::v),small⟩ rfl
    rw [same]
    have cast : (A.layer ⟨(i::v).length,len⟩ ⟨ears S (i::v),small⟩ (cell (src S rev i)):ℝ)≤
      (A.step b (cell (src S rev i)) (cell (dst S rev i)):ℝ)+(A.layer ⟨v.length,by omega⟩ ⟨ears S v,k⟩ (cell (dst S rev i)):ℝ) := by exact_mod_cast step
    change _≤10000000*(price i+total price v)
    linarith only [cast,cost,sub]

theorem close_sound (A : Tables) {t : Fin 6} {e : Fin 3} (ok : validate A t e=true)
    (S : Finset Slot) (cell : Slot→Cell) (price : Slot→ℝ) (u w : Slot) (left right : List Slot)
    (lpath : follows S true u left=true) (rpath : follows S false w right=true)
    (ln : left.length=(17-t.val-e.val)/2) (rn : right.length=(17-t.val-e.val+1)/2)
    (counted : ears S left+ears S right=e.val) (ts : 2≤t.val)
    (costL : ∀ i∈left,(A.step (decide (i∈S)) (cell (src S true i)) (cell (dst S true i)):ℝ)≤10000000*price i)
    (costR : ∀ i∈right,(A.step (decide (i∈S)) (cell (src S false i)) (cell (dst S false i)):ℝ)≤10000000*price i)
    {v : ℝ} (jump : (A.jump (cell u) (cell w):ℝ)≤10000000*v) :
    5303/250<(total price left+total price right+v)+2*Real.pi*((slope:ℝ)+(DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta:ℝ)) := by
  unfold validate at ok
  obtain ⟨both,cl⟩ := Bool.and_eq_true_iff.mp ok
  unfold closure at cl
  obtain ⟨z,a⟩ := Bool.and_eq_true_iff.mp both
  have nl : left.length<9 := by omega
  have nr : right.length<9 := by omega
  have el : ears S left<3 := by omega
  have er : ears S right<3 := by omega
  have l := route_sound A z a S cell price true u left lpath nl el costL
  have r := route_sound A z a S cell price false w right rpath nr er costR
  have base := (of_decide_eq_true cl) ⟨left.length,nl⟩ ⟨right.length,nr⟩ ln rn
    ⟨ears S left,el⟩ ⟨ears S right,er⟩ counted (cell u) (cell w)
  have fee : (threshold:ℝ)≤(A.jump (cell u) (cell w):ℝ)+
    (A.layer ⟨left.length,nl⟩ ⟨ears S left,el⟩ (cell u):ℝ)+(A.layer ⟨right.length,nr⟩ ⟨ears S right,er⟩ (cell w):ℝ) := by exact_mod_cast base
  norm_num [threshold,slope,DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta] at fee ⊢
  linarith only [Real.pi_gt_d4,fee,l,r,jump]

end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics
