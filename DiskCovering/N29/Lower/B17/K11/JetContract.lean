module

public import DiskCovering.N29.Lower.B17.K11.JetDual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
open Exact.Interval
open scoped BigOperators

structure Region where
  lo : Vector ℚ 5
  hi : Vector ℚ 5
  deriving DecidableEq,Inhabited
def initial : Region := ⟨Vector.replicate 5 (-1),Vector.replicate 5 1⟩
def Admits (b : Region) (x : Fin 5→ℝ) := ∀ j,(b.lo.get j:ℝ)≤x j ∧ x j≤b.hi.get j
def res := (32768:ℚ)
def down (x : ℚ) := (⌊res*x⌋:ℚ)/res
def up (x : ℚ) := -down (-x)
theorem down_le (x : ℚ) : down x≤x :=
  (div_le_iff₀ (by norm_num [res])).mpr (by simpa [mul_comm] using Int.floor_le (res*x))
theorem le_up (x : ℚ) : x≤up x := by dsimp [up];linarith only [down_le (-x)]

def clip (f : Form) (b : Region) : Region :=
  let rhs (i : Fin 5):= -(majorant f+rest f.grad b.lo b.hi i)
  ⟨Vector.ofFn (fun i=>if 0<f.grad.get i then max (b.lo.get i) (down (rhs i/f.grad.get i)) else b.lo.get i),
    Vector.ofFn (fun i=>if f.grad.get i<0 then min (b.hi.get i) (up (rhs i/f.grad.get i)) else b.hi.get i)⟩

theorem clip_safe {f : Form} {b : Region} {x : Fin 5→ℝ} (box : Admits b x)
    (h : 0≤(majorant f:ℝ)+lpart f x) : Admits (clip f b) x := by
  intro i
  let rhs:= -(majorant f+rest f.grad b.lo b.hi i)
  have c : (rhs:ℝ)≤(f.grad.get i:ℝ)*x i := by simpa [rhs] using projected box h i
  have a:=box i
  constructor
  · dsimp [clip]
    rw [get_ofFn]
    split_ifs with positive
    · push_cast
      apply max_le a.1
      have floor : (down (rhs/f.grad.get i):ℝ)≤(rhs:ℝ)/f.grad.get i := by exact_mod_cast down_le _
      exact floor.trans ((div_le_iff₀ (by exact_mod_cast positive : (0:ℝ)<f.grad.get i)).mpr (by simpa [mul_comm] using c))
    · exact a.1
  · dsimp [clip]
    rw [get_ofFn]
    split_ifs with neg
    · push_cast
      apply le_min a.2
      have ceil : (rhs:ℝ)/f.grad.get i≤(up (rhs/f.grad.get i):ℝ) := by exact_mod_cast le_up _
      apply le_trans _ ceil
      by_contra! fail
      have g : (f.grad.get i:ℝ)<0 := by exact_mod_cast neg
      have d:=mul_lt_mul_of_neg_right fail g
      rw [div_mul_cancel₀ _ g.ne] at d
      linarith only [d,(show (rhs:ℝ)≤x i*(f.grad.get i:ℝ) by simpa [mul_comm] using c)]
    · exact a.2

def projectRows (cs : List Form) (b : Region) := cs.foldl (fun b f=>clip f b) b
theorem project_safe {cs : List Form} {b : Region} {x : Fin 5→ℝ} (h : Admits b x)
    (rows : ∀ f∈cs,0≤(majorant f:ℝ)+lpart f x) : Admits (projectRows cs b) x := by
  induction cs generalizing b with
  | nil => exact h
  | cons f fs ih =>
    exact ih (clip_safe h (rows f (by simp))) (fun a m=>rows a (by simp [m]))

def passes (cs : List Form) (b : Region) : ℕ→Region
  | 0=>b
  | n+1=>passes cs (projectRows cs b) n
theorem passes_safe {cs : List Form} {b : Region} {x : Fin 5→ℝ} (h : Admits b x)
    (rows : ∀ f∈cs,0≤(majorant f:ℝ)+lpart f x) (n : ℕ) : Admits (passes cs b n) x := by
  induction n generalizing b with
  | zero => exact h
  | succ n ih => exact ih (project_safe h rows)

def restrictions (B : FaceBox) := (List.finRange 5).map (fun j=>(forms B).get j)
def contracted (B : FaceBox) := passes (restrictions B) initial 3
theorem original_contract {B : FaceBox} {t : Vars} (h : Inside B t) (e : Edges t) :
    Admits (contracted B) (normalized B t) := by
  apply passes_safe
  · intro i;simpa [initial, Vector.get] using abs_le.mp ((normalizes h).1 i)
  · intro f m;obtain ⟨j,_,rfl⟩:=List.mem_map.mp m;exact necessary h e j

def empty (b : Region) := decide (∃ i : Fin 5,b.hi.get i<b.lo.get i)
theorem empty_excludes {b : Region} {x : Fin 5→ℝ} (h : Admits b x) (p : empty b=true) : False := by
  obtain ⟨i,neg⟩:=of_decide_eq_true p
  exact (not_lt_of_ge ((h i).1.trans (h i).2)) (by exact_mod_cast neg)

def fromNormal (B : FaceBox) (b : Region) : FaceBox :=
  let span (i : Fin 5) : Bounds :=
    let A:=(boxes B).get i
    ⟨max A.lo (line A+width A*b.lo.get i),min A.hi (line A+width A*b.hi.get i)⟩
  ⟨span 0,span 1,span 2,span 3,span 4⟩
theorem physical_contraction {B : FaceBox} {t : Vars} {b : Region} (h : Inside B t) (adm : Admits b (normalized B t)) :
    Inside (fromNormal B b) t := by
  have co (i : Fin 5) : Contains ((boxes B).get i) ((coordinates t).get i) := by
    rcases h with ⟨a,b,c,d,e⟩;fin_cases i <;> first | exact a | exact b | exact c | exact d | exact e
  have by_slot (i : Fin 5) : Contains ((boxes (fromNormal B b)).get i) ((coordinates t).get i) := by
    let A:=(boxes B).get i
    let y:=(coordinates t).get i
    let z:=normalized B t i
    have v : Contains A y := co i
    have w : (0:ℝ)≤width A := by dsimp [width];push_cast;linarith only [v.1,v.2]
    have h0 : Holds (input B i) (normalized B t) y := (normalizes h).2 i
    have id : y=(line A:ℝ)+(width A:ℝ)*z := by
      have t0 : |y-((line A:ℝ)+(width A:ℝ)*z)|≤0 := by
        simpa [Holds,input,axis,lpart,get_ofFn,apply_ite,ite_mul,A,z] using h0
      exact sub_eq_zero.mp (abs_nonpos_iff.mp t0)
    have lo:=mul_le_mul_of_nonneg_left (adm i).1 w
    have hi:=mul_le_mul_of_nonneg_left (adm i).2 w
    have bounds : ((max A.lo (line A+width A*b.lo.get i):ℚ):ℝ)≤y ∧ y≤((min A.hi (line A+width A*b.hi.get i):ℚ):ℝ) := by
      push_cast
      exact ⟨max_le v.1 (by linarith only [lo,id]),le_min v.2 (by linarith only [hi,id])⟩
    fin_cases i <;> with_unfolding_all exact bounds
  exact ⟨by_slot 0,by_slot 1,by_slot 2,by_slot 3,by_slot 4⟩

theorem reduced {B : FaceBox} {t : Vars} (h : Inside B t) (e : Edges t) :
    Inside (fromNormal B (contracted B)) t := physical_contraction h (original_contract h e)

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
