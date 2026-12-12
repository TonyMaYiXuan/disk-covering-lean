module

public import DiskCovering.N24.Lower.B15.Radial.DirectGrid
meta import DiskCovering.N24.Lower.B15.Radial.DirectGrid

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial.DirectPrice
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B15.Radial.SevenResponseData DiskCovering.N24.Lower.B15.Radial.SevenHessian
open scoped BigOperators
abbrev Six := Fin 6 → Port
def count (v : Six) (m : Pair) := ((List.ofFn v).filter (inside m)).length
def sixScale : Int := 6*10^12
def seedScale : Int := 10000
def energyScale : Int := (DiskCovering.N24.Lower.B15.Radial.SevenResponseData.scale:Int)*sixScale*seedScale^2
def cellScale : Int := unit*10000*125000*4096
def top (v : Six) (m : Pair) : Int :=
  let t := count v m
  (t:Int)*pick m false (t-1)+(6-(t:Int))*pick m false t+6*5000000
def clip (v : Six) (m : Pair) := max (-sixScale) (min sixScale (top v m))
def slip (v : Six) (m : Pair) := max 0 (top v m-sixScale)
def localH (v : Six) (m : Pair) (i : Port) : Int :=
  let l := (pair m).1
  let r := (pair m).2
  (stiffness m:Int)*((if i=l then sixScale*seed l-clip v m*seed r else 0)+
                     (if i=r then sixScale*seed r-clip v m*seed l else 0))
def H (v : Six) (i : Port) := ∑ m,localH v m i
def binCost (h : Int) (k : Bin) : Int :=
  h*(2*seedScale*10000*125000*4096)*radiusInt k-
    (11357*9861*unit*energyScale)*((k.val:Int)+1)
def minCost (h : Int) : Int :=
  (List.finRange 4096).foldr (fun k tail => min (binCost h k) tail) (binCost h 0)
def score (v : Six) : ℚ :=
  let h := Array.ofFn (H v)
  let get := fun i : Port => h.getD i.val 0
  let m := ∑ i : Port,minCost (get i)
  let shift := (∑ i : Port,get i*seed i)+18*seedScale^2*(∑ j : Pair,(stiffness j:Int)*slip v j)
  ((m-shift*cellScale: Int):ℚ)/((energyScale*cellScale:Int):ℚ)
def goal : ℚ := 1-(11357/10000)*(1-8*DiskCovering.N24.Lower.B15.Radial.SevenGapData.cap)
def test (v : Six) := decide ((∀ i,0<H v i) ∧ goal+35/100000<score v)

private theorem fold_below {α : Type*} (f : α → Int) (s : List α) (z : Int) {x : α} (hx : x∈s) :
    s.foldr (fun k rest => min (f k) rest) z≤f x := by
  induction s with
  | nil => simp at hx
  | cons a s ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem minCost_le (h : Int) (k : Bin) : minCost h≤binCost h k :=
  fold_below _ _ _ (List.mem_finRange k)

def ordered (v : Six) : Six :=
  fun i => ((List.ofFn v).mergeSort (fun a b => decide (a≤b))).getD i.val 0

private theorem ordered_perm (v : Six) : (List.ofFn v).Perm (List.ofFn (ordered v)) := by
  let L := (List.ofFn v).mergeSort (fun a b => decide (a≤b))
  have hp : L.Perm (List.ofFn v) := List.mergeSort_perm _ _
  have len : L.length=6 := hp.length_eq.trans (by simp)
  have e : List.ofFn (ordered v)=L := by
    apply List.ext_getElem
    · simpa using len.symm
    · intro n h₁ h₂
      rw [List.getElem_ofFn]
      change L.getD n 0 = L[n]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]
  rw [e]; exact hp.symm

private theorem ordered_increasing (v : Six) {i j : Fin 6} (hij : i<j) : ordered v i≤ordered v j := by
  let L := (List.ofFn v).mergeSort (fun a b => decide (a≤b))
  have len : L.length=6 := (List.mergeSort_perm _ _).length_eq.trans (by simp)
  have hL : L.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) _
  have ha : i.val<L.length := len.symm ▸ i.isLt
  have hb : j.val<L.length := len.symm ▸ j.isLt
  simpa [ordered,L,List.getD_eq_getElem?_getD,ha,hb] using
    (List.pairwise_iff_getElem.mp hL _ _ ha hb hij)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem ordered_cases : ∀ a b c d e f : Port,
    a≤b → b≤c → c≤d → d≤e → e≤f → test ![a,b,c,d,e,f]=true := by native_decide

theorem tests (v : Six) : test v=true := by
  let u := ordered v
  have ho := ordered_cases (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
    (ordered_increasing v (i := 0) (j := 1) (by decide))
    (ordered_increasing v (i := 1) (j := 2) (by decide))
    (ordered_increasing v (i := 2) (j := 3) (by decide))
    (ordered_increasing v (i := 3) (j := 4) (by decide))
    (ordered_increasing v (i := 4) (j := 5) (by decide))
  have e : ![u 0,u 1,u 2,u 3,u 4,u 5]=u := by funext j; fin_cases j <;> rfl
  rw [e] at ho
  have eq : count u=count v := by
    funext m
    exact ((ordered_perm v).filter _).length_eq.symm
  have hH : H u = H v := by
    funext i
    simp only [H, localH, clip, top, eq]
  have hs : score u = score v := by
    simp only [score, slip, top, eq, hH]
  unfold test at ho ⊢
  rwa [hH, hs] at ho

end DiskCovering.N24.Lower.B15.Radial.DirectPrice
