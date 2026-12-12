module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow
meta import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanFrame
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles Leaves.K9.LeafNineMount Leaves.K9.LeafNineTariff DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.OwnerWindows
open scoped Fin.NatCast

def pos (a : Fin 17) (back : Bool) (j : Nat) : Fin 17:=if back then a-(j:Fin 17) else a+(j:Fin 17)
def liftTurn (a : Fin 17) (back : Bool) (j : Nat) : Int:=
  if back then seam (pos a back j) a else seam a (pos a back j)
def pair (a : Fin 17) (back : Bool) (h : Nat) :=
  if back then (pos a back h,a) else (a,pos a back h)
def edge (a : Fin 17) (back : Bool) (j : Nat) :=
  if back then pos a back (j+1) else pos a back j

private theorem law : ∀a : Fin 17,∀b : Bool,∀i : Fin 17,i.val<16 →
    (if b then (pos a b (i.val+1)=edge a b i.val ∧ pos a b i.val=edge a b i.val+1)
     else (pos a b i.val=edge a b i.val ∧ pos a b (i.val+1)=edge a b i.val+1)) ∧
    (liftTurn a b (i.val+1)-liftTurn a b i.val:ℚ)=wrap (edge a b i.val) (edge a b i.val+1):=by native_decide

noncomputable section

def lifted (x : Fin 17→ℝ) (a : Fin 17) (back : Bool) (j : Nat):=
  (if back then -x (pos a back j) else x (pos a back j))+(liftTurn a back j:ℝ)

theorem increment (x : Fin 17→ℝ) (a : Fin 17) (back : Bool) (j : Nat) (lt:j<16) :
    lifted x a back (j+1)-lifted x a back j=gaps x (edge a back j):=by
  let i:Fin 17:=⟨j,by omega⟩
  obtain ⟨e,turn⟩:=law a back i lt
  have step:(liftTurn a back (j+1):ℝ)-(liftTurn a back j:ℝ)=(wrap (edge a back j) (edge a back j+1):ℝ):=by exact_mod_cast turn
  cases b:back <;> simp only [b,Bool.false_eq_true,ite_false,ite_true] at e step ⊢
  all_goals
    obtain ⟨r,s⟩:=e
    dsimp only [i] at r s
    simp only [lifted,gaps,Bool.false_eq_true,ite_false,ite_true,r,s]
    linarith only [step]

theorem interval (x : Fin 17→ℝ) (a : Fin 17) (back : Bool) (h : Nat) :
    lifted x a back h-lifted x a back 0 =
    x (pair a back h).2-x (pair a back h).1+(seam (pair a back h).1 (pair a back h).2:ℝ):=by
  cases back <;> simp [lifted,liftTurn,pair,pos,seam] <;> ring

theorem boundary (x : Fin 17→ℝ) (a : Fin 17) (back : Bool) (j : Nat) :
    Leaves.K9.LeafNineMount.mirror back (boundaryPoint (x (pos a back j)))=boundaryPoint (lifted x a back j):=by
  cases back <;> simp only [lifted,liftTurn,Leaves.K9.LeafNineMount.mirror,seam,Bool.false_eq_true,ite_false,ite_true]
  all_goals split <;> simp [boundaryPoint,Real.cos_neg,Real.sin_neg,mul_neg,
    mul_add,Real.cos_add_two_pi,Real.sin_add_two_pi]

end

def triMem (t : Triangle) (j : Nat):Bool:=decide (j∈[t.1,t.2.1,t.2.2])
def twoOwners (j a b : Nat):Bool :=
  decide (j<17 ∧ ((a=17+j ∧ b=17+(j+1)%17) ∨ (b=17+j ∧ a=17+(j+1)%17)))

def equalAt (S : Source) (j a b : Nat):Bool:=
  twoOwners j a b || (decide (S.witnessStart≤j) &&
    S.faces[j-S.witnessStart]?.any (fun t=>triMem t a && triMem t b))

noncomputable section
variable {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=17)
variable {S : Source} (C : Chart D hb S)

theorem equal_original (j a b : Nat) (yes:equalAt S j a b=true) :
    sqDist (point D hb C (node j)) (point D hb C (node a))=
    sqDist (point D hb C (node j)) (point D hb C (node b)):=by
  rcases Bool.or_eq_true_iff.mp yes with owner|face
  · obtain ⟨jl,e⟩:=of_decide_eq_true owner
    let i:Fin 17:=⟨j,jl⟩
    have eq:sqDist (point D hb C (node j)) (point D hb C (node (17+j)))=
        sqDist (point D hb C (node j)) (point D hb C (node (17+(j+1)%17))):=by
      have nx:(i+1).val=(j+1)%17:=by simp [i,Fin.val_add]
      have lt:17+i.val<S.witnessStart:=by have:=C.first;omega
      have lt':17+(i+1).val<S.witnessStart:=by have:=C.first;have:=(i+1).isLt;omega
      rw [←nx,show point D hb C (node j)=_ from pin D hb C i,
        site D hb C _ (by omega) lt,site D hb C _ (by omega) lt',dist_mirror,dist_mirror,C.owner,C.owner]
      rcases endpoints D hb C.start i C.back with ⟨u,v⟩|⟨v,u⟩
      · rw [u,v];exact D.boundary.switch_equidistant _
      · rw [u,v];exact (D.boundary.switch_equidistant _).symm
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact eq
    · exact eq.symm
  · obtain ⟨lo,t⟩:=Bool.and_eq_true_iff.mp face
    have bound:=of_decide_eq_true lo
    cases v:S.faces[j-S.witnessStart]? with
    | none=>simp [v] at t
    | some f=>
      have both:triMem f a && triMem f b=true:=by simpa [v] using t
      obtain ⟨am,bm⟩:=Bool.and_eq_true_iff.mp both
      have fm:(f,j-S.witnessStart)∈S.faces.zipIdx:=List.mk_mem_zipIdx_iff_getElem?.mpr v
      have ilt: j-S.witnessStart<S.faces.length:=(List.mem_zipIdx' fm).1
      obtain ⟨al,ah,af⟩:=C.corners _ _ fm a (of_decide_eq_true am)
      obtain ⟨bl,bh,bf⟩:=C.corners _ _ fm b (of_decide_eq_true bm)
      rw [show j=S.witnessStart+(j-S.witnessStart) by omega,witness D hb C ilt,
        site D hb C a al ah,site D hb C b bl bh,dist_mirror,dist_mirror]
      exact D.witness_equal_distance _ af bf

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanFrame
