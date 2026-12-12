module

public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Energy.Schur.HermitianSchur
meta import DiskCovering.Energy.Schur.HermitianSchur

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.TipStar
open Geometry.Basic (cross)
open DiskCovering.Exact.Certificate
open Energy.Schur.Exact.HermitianSchur

def payload : CompactStream.Payload := ⟨31, "00C1&1p)vc5fKm$QZ,N!B;ABe37?+60H@uG01HHjI#f)a*3cJsK)D78u^(6(VmXy=U];8NKmaGj(J@)k05"⟩
attribute [irreducible] payload
def weights : Array Nat:=(CompactStream.parse payload (CompactStream.readList CompactStream.readNat)).getD [] |>.toArray
def pay (b : Bool) (i : Fin 15) := weights.getD ((if b then 15 else 0)+i.val) 0
def vertex (j : Nat) : Fin 10 := Fin.ofNat 10 (10-j)
def sites : Array Nat:=#[0,1,2,0,2,3,0,3,4,0,4,1,3,5,4]
def rod (i : Fin 15) : Atom 10 :=
  let w:=vertex (6+i.val/3)
  let s:=sites.getD i.val 0
  if s=0 then .norm w else .rod w (vertex s)
def sign (b:Bool) : ℚ:=if b then -1 else 1
def charges (b : Bool) : Terms 10:=List.ofFn fun i : Fin 15=>((2*pay b i:ℚ),rod i)
def areaTerms (b c:Bool) : Terms 10:=
  [(-100000*sign b,.cross (vertex 1) (vertex 2)),(-100000,.cross (vertex 2) (vertex 3)),
   (-100000,.cross (vertex 3) (vertex 4)),(-100000,.cross (vertex 4) (vertex 1)),
   (-100000*sign c,.cross (vertex 3) (vertex 5)),(-100000*sign c,.cross (vertex 5) (vertex 4)),
   (-100000*sign c,.cross (vertex 4) (vertex 3))]

theorem checked : ∀ b c : Bool,check (charges b++areaTerms b c)=true ∧
    (∑ i : Fin 15,pay b i)<514900 :=by native_decide

end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.TipStar
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.TipStar
open Geometry.Basic (cross)
open Energy.Schur.Exact.HermitianSchur
open scoped BigOperators

private theorem append_value (z : Fin 10 → Point) (xs ys : Terms 10) :
    eval z (xs++ys)=eval z xs+eval z ys := by
  induction xs with
  | nil => simp [eval]
  | cons x xs ih => rcases x with ⟨a,v⟩; simp [eval,ih,add_assoc]

private theorem list_value (z : Fin 10 → Point) (xs : Terms 10) :
    eval z xs=(xs.map (fun u=> (u.1:ℝ)*u.2.eval z)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨a,v⟩; simp only [eval,List.map_cons,List.sum_cons,ih]

noncomputable def sweep (z : Fin 10 → Point) (b c : Bool) : ℝ :=
  let det := fun i j=>cross (z (vertex i)) (z (vertex j))
  ((sign b:ℝ)*det 1 2 + det 2 3 + det 3 4 + det 4 1 +
    (sign c:ℝ)*(det 3 5+det 5 4+det 4 3))/2

/-- The two free orientations allow either side for the SOO and for the opposite deep triangle. -/
theorem upper (z : Fin 10 → Point) (b c : Bool) (paid : ∀ i : Fin 15,(rod i).eval z≤1) :
    sweep z b c < 5149/1000 := by
  have positive:=check_sound _ (checked b c).1 z
  rw [append_value] at positive
  have energy : eval z (charges b) = ∑ i : Fin 15,2*(pay b i:ℝ)*(rod i).eval z := by
    rw [list_value]
    simp only [charges, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
      Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  have signed : eval z (areaTerms b c)= -200000*sweep z b c := by
    cases b <;> cases c <;> norm_num [areaTerms,sweep,sign,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] <;> ring
  have bound : (∑ i : Fin 15,2*(pay b i:ℝ)*(rod i).eval z)≤∑ i : Fin 15,2*(pay b i:ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    simpa using (mul_le_mul_of_nonneg_left (paid i) (by positivity : 0≤2*(pay b i:ℝ)))
  have cost : (∑ i : Fin 15,(pay b i:ℝ))<514900 := by exact_mod_cast (checked b c).2
  rw [←Finset.mul_sum] at bound
  rw [energy,signed] at positive
  linarith

/-- The two exterior signs can be selected from the actual positive areas. -/
theorem absolute_ends (z : Fin 10 → Point) (paid : ∀ i : Fin 15,(rod i).eval z≤1) :
    let det := fun i j=>cross (z (vertex i)) (z (vertex j))
    (|det 1 2| + det 2 3 + det 3 4 + det 4 1 + |det 3 5+det 5 4+det 4 3|)/2 < 5149/1000 := by
  dsimp only
  let a:=cross (z (vertex 1)) (z (vertex 2))
  let t:=cross (z (vertex 3)) (z (vertex 5))+cross (z (vertex 5)) (z (vertex 4))+
    cross (z (vertex 4)) (z (vertex 3))
  let bit (s : ℝ) : Bool:=decide (s<0)
  have pick (s : ℝ) : (sign (bit s):ℝ)*s=|s| := by
    by_cases h:s<0
    · simp [sign,bit,h,abs_of_neg h]
    · simp [sign,bit,h,abs_of_nonneg (le_of_not_gt h)]
  have h:=upper z (bit a) (bit t) paid
  change ((sign (bit a):ℝ)*a+_+_+_+(sign (bit t):ℝ)*t)/2 < _ at h
  rwa [pick,pick] at h

end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.TipStar
