module

public import DiskCovering.N29.Lower.Residual.Twelve.AreaPlacement

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price
open Bridge.Receiver.BridgeLeaf (Slot)
open DiskCovering.N29.Lower.Residual.Receiver (table)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form DiskCovering.N29.Lower.Classification Classification.OriginalArea
open scoped BigOperators Classical Fin.NatCast
noncomputable section

abbrev Expr := Terms 69
abbrev A69 := Atom 69
def sq (a b : Node) := atom (.sq a b)
def sc (a b : Node) := atom (.scalar a b)
def det (a b : Node) := atom (.determinant a b)
def norm (a : Node) := sc a a
def area {m : ℕ} [NeZero m] (f : Fin m→Node) : Expr := weight (1/2) (all fun i => det (f i) (f (i+1)))
def tri (t : Triple) : Expr :=
  weight (1/2) (det (center t.1) (center t.2.1)++det (center t.2.1) (center t.2.2)++det (center t.2.2) (center t.1))
def O (i : Slot) := center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O i)
def Snode (i : S) := center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V i)
def fanSum (w : Slot→ℕ) : Expr := all fun i : Slot =>
  ((List.range (w i-1)).map (fun j => tri (ss w i j))).flatten
def objective := area q++weight (1/8) (all (fun i : Slot => sq (q i) (q (i+1))))

structure CellN (n : ℕ) where
  form : Terms n
  radius : ℚ
  constant : ℚ
  signed : Bool := false

abbrev Cell := CellN 69

def hand (i : Slot) : Cell := ⟨sq (q i) (O i)++sq (q i) (O (i+1)),2,0,false⟩
def rod (t : Vector Triple 26) (j : Face) (k : Fin 3) := sq (witness j) (center (atSite (t.get j) k))
def facial (t : Vector Triple 26) (j : Face) : Cell := ⟨all (rod t j),3,0,false⟩
def equalFace (t : Vector Triple 26) (j : Face) (k : Fin 2) : Cell := ⟨rod t j k.succ++weight (-1) (rod t j 0),0,0,true⟩
def equalHand (i : Slot) : Cell := ⟨sq (q i) (O i)++weight (-1) (sq (q i) (O (i+1))),0,0,true⟩
def unit (i : Slot) : Cell := ⟨norm (q i),0,1,true⟩

def bounds (w : Slot→ℕ) : Fin 6→Cell :=
  let h := area Snode
  let fan := fanSum w
  ![⟨area O,39*faceCap-27/100,0,false⟩,⟨h,13*faceCap-27/100,0,false⟩,
    ⟨h++fan,22*faceCap-27/100,0,false⟩,⟨weight (-1) (h++fan),0,0,false⟩,
    ⟨weight (-1) h,0,0,false⟩,⟨weight (-1) fan,0,0,false⟩]
def interval (i j : Slot) (p : Phase) : Cell :=
  ⟨weight (-p.c) (sc (q i) (q j))++weight (-p.s) (det (q i) (q j)),0,p.intercept,false⟩
def pair (k : Fin 136) : Slot×Slot :=
  let i := ((k.val/8:ℕ):Slot)
  (i,i+((k.val%8+1:ℕ):Slot))
def lookup (D : Table) (i j : Slot) :=
  let lo := -entry D j i+Bridge.Receiver.BridgeLeaf.Window.wrap i j
  let hi := entry D i j+Bridge.Receiver.BridgeLeaf.Window.wrap i j
  (List.finRange numPhases).find? fun k => decide ((phase k).lo=lo ∧ (phase k).hi=hi)
def phaseTable (id : Id) : Vector Phase 136 :=
  let D := table id
  Vector.ofFn fun k =>
    let z := pair k
    phase ((lookup D z.1 z.2).getD ⟨0,by decide⟩)

def rows (w : Slot→ℕ) (T : Vector Triple 26) (p : Vector Phase 136) (e : Fin 271) : Cell :=
  if h : e.val<17 then hand ⟨e.val,h⟩
  else if _h : e.val<43 then facial T ⟨e.val-17,by omega⟩
  else if _h : e.val<49 then bounds w ⟨e.val-43,by omega⟩
  else if _h : e.val<185 then
    let k : Fin 136 := ⟨e.val-49,by omega⟩
    interval (pair k).1 (pair k).2 (p.get k)
  else if _h : e.val<237 then equalFace T ⟨(e.val-185)/2,by omega⟩ (((e.val-185:ℕ):Fin 2))
  else if _h : e.val<254 then equalHand ⟨e.val-237,by omega⟩
  else unit ⟨e.val-254,by omega⟩

abbrev Tags := Fin 271
def D : ℚ := 10^10
def combined {m v : ℕ} (obj : Terms v) (c : Fin m→ℤ) (b : Fin m→CellN v) := weight (-D) obj++all (fun e => weight (c e:ℚ) (b e).form)
def total (c : Tags→ℤ) (b : Tags→Cell) : Expr := combined objective c b
def rate {m v : ℕ} (c : Fin m→ℤ) (b : Fin m→CellN v) := ∑ e,(c e:ℚ)*(b e).radius
def fee {m v : ℕ} (c : Fin m→ℤ) (b : Fin m→CellN v) := ∑ e,(c e:ℚ)*(b e).constant
def Valid {v : ℕ} (z : Fin v→Point) (r : ℝ) (p : CellN v) :=
  let rhs := (p.radius:ℝ)*r^2+(p.constant:ℝ)
  if p.signed then value z p.form=rhs else value z p.form≤rhs
def numeric {m v : ℕ} (c : Fin m→ℤ) (b : Fin m→CellN v) := decide ((∀ e,(b e).signed=false → 0≤c e) ∧
    0≤rate c b ∧ rate c b*Root.cap^2+fee c b<D*floorCharge)

theorem expense {m v : ℕ} {objective : Terms v} (z : Fin v→Point) {r : ℝ} (nn : 0≤r) (cap : r≤(Root.cap:ℝ)) {b : Fin m→CellN v} {c : Fin m→ℤ}
    (feasible : ∀ e,Valid z r (b e)) (checked : numeric c b=true) (psd : pd (combined objective c b)=true)
    (obj : (floorCharge:ℝ)≤value z objective) : False := by
  obtain ⟨cost,hr,strict⟩ := of_decide_eq_true checked
  have paid (e : Fin m) : (c e:ℝ)*value z (b e).form≤(c e:ℝ)*((b e).radius*r^2+(b e).constant) := by
    by_cases sign : (b e).signed=true
    · exact (congrArg (fun t : ℝ => (c e:ℝ)*t) (by simpa [Valid,sign] using feasible e)).le
    · apply mul_le_mul_of_nonneg_left (by simpa [Valid,sign] using feasible e)
      exact_mod_cast cost e (by cases h : (b e).signed <;> simp_all)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => paid e)
  simp only [mul_add,←mul_assoc,Finset.sum_add_distrib,←Finset.sum_mul] at sum
  have H := nonnegative psd z
  simp only [combined,value_append,value_weight,value_all,Rat.cast_neg,Rat.cast_intCast] at H
  have limit := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn cap 2) (by exact_mod_cast hr : 0≤(rate c b:ℝ))
  have gap : (rate c b:ℝ)*(Root.cap:ℝ)^2+(fee c b:ℝ)<(D:ℝ)*(floorCharge:ℝ) := by exact_mod_cast strict
  have rateEq : (rate c b:ℝ)=∑ e,(c e:ℝ)*((b e).radius:ℝ) := by unfold rate;push_cast;rfl
  have flat : (fee c b:ℝ)=∑ e,(c e:ℝ)*(b e).constant := by unfold fee;push_cast;rfl
  rw [rateEq,flat] at gap
  rw [rateEq] at limit
  have bottom := mul_le_mul_of_nonneg_left obj (by norm_num [D] : 0≤(D:ℝ))
  linarith only [gap,limit,sum,H,bottom]

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price
