module

public import DiskCovering.N25.Lower.B15.OwnerChord.Circle
public import DiskCovering.N25.Lower.Classification.B14FaceBudget
meta import DiskCovering.N25.Lower.B15.OwnerChord.Circle
meta import DiskCovering.N25.Lower.Classification.B14FaceBudget

@[expose] public section

/-! One thirty-point comparison for each cyclic distance of two disjoint
owner ears. The clipped region is charged only for its remaining original
triangles. The two circle functionals use the same original gap variables. -/

namespace DiskCovering.N25.Lower.B15.TwoEars
open DiskCovering.Geometry.Basic (cross dot sqNorm)

open Classification.B14OrientedForm
open DiskCovering.N25.Lower.B15.OwnerChord (I V T O Z cycle R2 faceCap objective)
open scoped BigOperators

def firstArc : DiskCovering.Geometry.Circle.RationalArcSupport.Certificate :=
  ⟨192169/5000000,192169/5000000,9709835/10000000,2391464/10000000,9709832/10000000,1/10000000⟩

def onePhase (i : I) : T :=
  [(firstArc.normalX/2,.rod (Z i) (Z (i+1))),(-firstArc.normalX/2,.norm (Z i)),
   (-firstArc.normalX/2,.norm (Z (i+1))),(-firstArc.normalY,.cross (Z i) (Z (i+1)))]

def triangle (i : I) : T :=
  [(1/2,.cross (O i) (O (i+1))), (1/2,.cross (O (i+1)) (O (i+2))),
   (1/2,.cross (O (i+2)) (O i))]

def clipped (d : I) : T := cycle O ++ scale (-1) (triangle 0) ++ scale (-1) (triangle d)

inductive Rule where
  | left (i : I)
  | right (i : I)
  | unit (i : I)
  | full
  | chord (second : Bool)
  | clipped
  | phase (four : Bool) (i : I)

def ordered : List Rule :=
  (List.finRange 15).flatMap (fun i => [.left i,.right i]) ++
  (List.finRange 15).map Rule.unit ++ [.full,.chord false,.chord true,.clipped] ++
  (List.finRange 15).map (Rule.phase false) ++ (List.finRange 15).map (Rule.phase true)

def key : Rule → Nat
  | .left i => 2*i.val
  | .right i => 2*i.val+1
  | .unit i => 30+i.val
  | .full => 45
  | .chord b => if b then 47 else 46
  | .clipped => 48
  | .phase b i => (if b then 64 else 49)+i.val

def item (d : I) (den : Nat) (q : Array Int) (rule : Rule) : Item 30 :=
  let price : ℚ := (q.getD (key rule) 0 : ℚ)/den
  match rule with
  | .left i => ⟨[(1,.rod (Z i) (O i))],R2,false,price⟩
  | .right i => ⟨[(1,.rod (Z i) (O (i+1)))],R2,false,price⟩
  | .unit i => ⟨[(1,.norm (Z i))],1,true,price⟩
  | .full => ⟨cycle O,33*faceCap,false,price⟩
  | .chord b =>
    let a : I := if b then d else 0
    ⟨[(1,.rod (O a) (O (a+2)))],4*R2,false,price⟩
  | .clipped => ⟨clipped d,31*faceCap,false,price⟩
  | .phase true i => ⟨DiskCovering.N25.Lower.B15.OwnerChord.phase i,-DiskCovering.N25.Lower.B15.OwnerChord.arc.offset,false,price⟩
  | .phase false i => ⟨onePhase i,-firstArc.offset,false,price⟩

def check (d : I) (den : Nat) (q : Array Int) : Bool :=
  decide (0<den ∧ q.size=79) && budgetCheck objective (ordered.map (item d den q)) (3567/1000)

theorem circle_checks : DiskCovering.Geometry.Circle.RationalArcSupport.check firstArc=true ∧ DiskCovering.Geometry.Circle.RationalArcSupport.check DiskCovering.N25.Lower.B15.OwnerChord.arc=true := by
  native_decide

noncomputable section

theorem onePhase_eval (p : V → Point) (i : I) : eval p (onePhase i) =
    -(firstArc.normalX:ℝ)*dot (p (Z i)) (p (Z (i+1))) -
      (firstArc.normalY:ℝ)*cross (p (Z i)) (p (Z (i+1))) := by
  simp only [onePhase,eval,Classification.B14OrientedForm.Atom.eval,sqNorm,sqDist,dot,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat]
  ring

theorem triangle_eval (p : V → Point) (i : I) :
    eval p (triangle i)=Classification.B14FaceBudget.triple (p (O i)) (p (O (i+1))) (p (O (i+2))) := by
  simp only [triangle,eval,Classification.B14OrientedForm.Atom.eval,Classification.B14FaceBudget.triple,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  ring

structure Realization (d : I) (p : V → Point) : Prop where
  left : ∀i, sqDist (p (Z i)) (p (O i))≤(R2:ℝ)
  right : ∀i, sqDist (p (Z i)) (p (O (i+1)))≤(R2:ℝ)
  unit : ∀i, sqNorm (p (Z i))=1
  area : eval p (cycle O)≤33*(faceCap:ℝ)
  ear₀ : sqDist (p (O 0)) (p (O 2))≤4*(R2:ℝ)
  ear₁ : sqDist (p (O d)) (p (O (d+2)))≤4*(R2:ℝ)
  remaining : eval p (clipped d)≤31*(faceCap:ℝ)
  phase₁ : ∀i, eval p (onePhase i)≤-(firstArc.offset:ℝ)
  phase₄ : ∀i, eval p (DiskCovering.N25.Lower.B15.OwnerChord.phase i)≤-(DiskCovering.N25.Lower.B15.OwnerChord.arc.offset:ℝ)

theorem excludes {d : I} {den : Nat} {q : Array Int} (gate : check d den q=true)
    (p : V → Point) (h : Realization d p) (lower : (3567/1000:ℝ)<eval p objective) : False := by
  have cap := budget_sound objective (ordered.map (item d den q)) (3567/1000)
    (Bool.and_eq_true_iff.mp gate).2 p (by
      intro t ht
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht
      cases r with
      | left i => simpa [item,Classification.B14OrientedForm.Item.Realized,eval,Classification.B14OrientedForm.Atom.eval] using h.left i
      | right i => simpa [item,Classification.B14OrientedForm.Item.Realized,eval,Classification.B14OrientedForm.Atom.eval] using h.right i
      | unit i => simpa [item,Classification.B14OrientedForm.Item.Realized,eval,Classification.B14OrientedForm.Atom.eval] using h.unit i
      | full => simpa [item,Classification.B14OrientedForm.Item.Realized] using h.area
      | chord b => cases b
                   · simpa [item,Classification.B14OrientedForm.Item.Realized,eval,Classification.B14OrientedForm.Atom.eval] using h.ear₀
                   · simpa [item,Classification.B14OrientedForm.Item.Realized,eval,Classification.B14OrientedForm.Atom.eval] using h.ear₁
      | clipped => simpa [item,Classification.B14OrientedForm.Item.Realized] using h.remaining
      | phase b i => cases b
                     · simpa [item,Classification.B14OrientedForm.Item.Realized] using h.phase₁ i
                     · simpa [item,Classification.B14OrientedForm.Item.Realized] using h.phase₄ i)
  norm_num at cap
  linarith

end
end DiskCovering.N25.Lower.B15.TwoEars
