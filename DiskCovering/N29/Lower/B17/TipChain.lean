module

public import DiskCovering.N29.Lower.B17.TipArea
public import DiskCovering.N29.Lower.B17.MixedSectorExit
meta import DiskCovering.N29.Lower.B17.TipArea
meta import DiskCovering.N29.Lower.B17.MixedSectorExit

@[expose] public section

/-! Signed boundary cancellation on the actual clipped owner polygon. The
oppositely oriented copies of each original internal link are checked before
taking any upper bound by unsigned triangles. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.TipChain
open Geometry.Basic (cross vsub)
open Geometry.Wheel.WheelTriangleGeometry DiskCovering.N29.Lower.B17.B17Unit22.TipArea
abbrev Edge := Nat × Nat

def polygon : List Nat → List Edge
  | [] => []
  | a::xs => (a::xs).zip (xs++[a])

def reverse (es : List Edge) := es.map Prod.swap
noncomputable def flux (p : Nat → Point) (es : List Edge) :=
  (es.map (fun e => cross (p e.1) (p e.2)/2)).sum

theorem flux_append (p : Nat → Point) (a b : List Edge) : flux p (a++b)=flux p a+flux p b := by
  simp [flux]

theorem reversed (p : Nat → Point) (es : List Edge) : flux p (reverse es)= -flux p es := by
  induction es with
  | nil => simp [reverse,flux]
  | cons a es ih =>
    change cross (p a.2) (p a.1)/2+flux p (reverse es)= -(cross (p a.1) (p a.2)/2+flux p es)
    rw [ih]
    dsimp [cross]; ring

theorem flat_flux {α : Type} (p : Nat → Point) (xs : List α) (E : α→List Edge) :
    flux p (xs.flatMap E)=(xs.map (fun i => flux p (E i))).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [flux_append,ih]

theorem trig_flux (p : Nat → Point) (a b c : Nat) :
    flux p (polygon [a,b,c])=signedTriangleArea (p a) (p b) (p c) := by
  change cross (p a) (p b)/2+(cross (p b) (p c)/2+(cross (p c) (p a)/2+0))=_
  dsimp [signedTriangleArea,cross,vsub]
  ring

theorem star_flux (p : Nat → Point) (a b c d z : Nat) :
    flux p (polygon [a,b,c,d])=fourStar (p z) (p a) (p b) (p c) (p d) := by
  change cross (p a) (p b)/2+
    (cross (p b) (p c)/2+(cross (p c) (p d)/2+(cross (p d) (p a)/2+0)))=_
  dsimp [DiskCovering.N29.Lower.B17.B17Unit22.TipArea.fourStar,signedTriangleArea,cross,vsub]
  ring

def triangleEdges : List Nat → List Edge
  | [a,b,c] => polygon [a,b,c]
  | _ => []

theorem triangle_abs (p : Nat→Point) (f : List Nat) :
    |flux p (triangleEdges f)|=rawArea p f := by
  rcases f with _ | ⟨a,rest⟩
  · simp [triangleEdges,rawArea,flux]
  rcases rest with _ | ⟨b,rest⟩
  · simp [triangleEdges,rawArea,flux]
  rcases rest with _ | ⟨c,rest⟩
  · simp [triangleEdges,rawArea,flux]
  cases rest with
  | nil =>
    rw [triangleEdges,trig_flux]
    simp [rawArea,signedTriangleArea,triangleArea,abs_div]
  | cons d ds => simp [triangleEdges,rawArea,flux]

def fs (w : List Int) (j : Nat) := (faceSites faces w).getD j []
def ordinary : List Nat := (List.range 15).map (·+2)
def skipped (w : List Int) (j : Nat) := j == cut w 1 || j == cut w 4
def charged (w : List Int) := (1::ordinary).filter (fun j => !skipped w j)
def credit (w : List Int) (j : Nat) : ℚ :=
  if j=1 then 18/5 else if skipped w j then 1 else 221/100

def pricesFit (w : List Int) : Bool := !skipped w 1 && decide (((1::ordinary).map (credit w)).sum = 3433/100)

def chord (j : Nat) : Edge := if j=1 then (0,2) else (j,(j+1)%17)
def rim : List Edge := (1::ordinary).map chord

def star₁ (w : List Int) := polygon [17,19,cut w 2,cut w 1]
def star₄ (w : List Int) := polygon [20,22,cut w 5,cut w 4]

def otherEdges (w : List Int) (j : Fin 39) :=
  let es := triangleEdges (fs w j.val)
  if j.val<27 ∨ j.val=29 ∨ j.val=33 then reverse es else es

def rhs (w : List Int) :=
  (charged w).flatMap (fun j => triangleEdges (fs w j)) ++
    reverse (star₁ w) ++ reverse (star₄ w) ++ otherSlots.flatMap (otherEdges w) ++
    polygon [17,19,27] ++ polygon [20,22,28]

def balances (w : List Int) : Bool :=
  let es := rim++reverse (rhs w)
  decide (es.Perm (reverse es))

/-- This is checked only for the 696 still-active two-tip words. -/
def selected (w : List Int) := decide (w.getD 2 0=w.getD 1 0+1 ∧ w.getD 5 0=w.getD 4 0+1)

def shape (w : List Int) := decide (cut w 2=(cut w 1+1)%17 ∧ cut w 5=(cut w 4+1)%17 ∧
    cut w 1 ∈ ordinary ∧ cut w 4 ∈ ordinary ∧ cut w 1≠cut w 4 ∧
    ∀ k : Fin 15, let j := k.val+2
    fs w j = [(fs w j).getD 0 0,j,(j+1)%17])

def allChecked := words.zipIdx.all fun e =>
  !(Sector.Mixed.Sample.remaining e.1 e.2 && selected e.1) || (balances e.1 && shape e.1 && pricesFit e.1 && DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix.validFaces e.1)

theorem checked : allChecked=true := by native_decide

theorem bound (w : List Int) (p : Nat → Point) (ok : balances w=true) :
    flux p rim ≤ ((charged w).map (fun j => rawArea p (fs w j))).sum+twoTipBudget w p := by
  let es := rim++reverse (rhs w)
  have perm : es.Perm (reverse es) := of_decide_eq_true ok
  have equal : flux p es=flux p (reverse es) :=
    (perm.map (fun (e : Edge) => cross (p e.1) (p e.2)/2)).sum_eq
  rw [reversed] at equal
  change flux p (rim++reverse (rhs w)) = -flux p (rim++reverse (rhs w)) at equal
  rw [flux_append,reversed] at equal
  have h : flux p rim=flux p (rhs w) := by linarith only [equal]
  have sum_le {α : Type} (xs : List α) (f g : α→ℝ) (lim : ∀ x,f x≤g x) :
      (xs.map f).sum≤(xs.map g).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => simpa only [List.map_cons,List.sum_cons] using add_le_add (lim a) ih
  have paid := sum_le (charged w) (fun j => flux p (triangleEdges (fs w j))) _
    (fun j => (le_abs_self _).trans_eq (triangle_abs p (fs w j)))
  have others := sum_le otherSlots (fun j => flux p (otherEdges w j)) (fun j => rawArea p (fs w j.val)) (by
    intro j
    dsimp [otherEdges]
    split
    · rw [reversed]; exact (neg_le_abs _).trans_eq (triangle_abs _ _)
    · exact (le_abs_self _).trans_eq (triangle_abs _ _))
  rw [h]
  simp only [rhs,flux_append,flat_flux,reversed,star₁,star₄,trig_flux,DiskCovering.N29.Lower.B17.B17Unit22.TipArea.twoTipBudget,DiskCovering.N29.Lower.B17.B17Unit22.TipArea.others]
  rw [star_flux p 17 19 (cut w 2) (cut w 1) 18,star_flux p 20 22 (cut w 5) (cut w 4) 21]
  have a := neg_le_abs (fourStar (p 18) (p 17) (p 19) (p (cut w 2)) (p (cut w 1)))
  have b := neg_le_abs (fourStar (p 21) (p 20) (p 22) (p (cut w 5)) (p (cut w 4)))
  simp only [fs] at paid others ⊢
  linarith only [paid,others,a,b,signedTriangleArea_le (p 17) (p 19) (p 27),
    signedTriangleArea_le (p 20) (p 22) (p 28)]

end DiskCovering.N29.Lower.B17.B17Unit22.TipChain
