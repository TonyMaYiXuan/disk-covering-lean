module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreChart
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells DiskCovering.N30.Lower.Classification B16.Individual.Classification
open Classification.EighteenFan.Dominant.Triangle DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Fin.NatCast

def reference (j : Fin 13) : Triangle:=
  if j.val<9 then (j.val,(j.val+1)%9,9+j.val/3)
  else if j.val<12 then
    let a:=j.val-9
    ((3*a+3)%9,9+(a+1)%3,9+a)
  else (9,10,11)

def mapId (start : Fin 9) (rev : Bool) (color : Fin 3→Fin 3) (v : ℕ) :=
  if v<9 then (if rev then start-(v:Fin 9) else start+(v:Fin 9)).val
  else 9+(color (v-9:ℕ)).val

def image (f : ℕ→ℕ) (rev : Bool) (t : Triangle) : Triangle:=
  if rev then (f t.2.1,f t.1,f t.2.2) else (f t.1,f t.2.1,f t.2.2)

def cyclic (t u : Triangle) : Prop:=t=u ∨ t=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror.turn u ∨ t=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror.turn (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror.turn u)
instance (t u : Triangle) : Decidable (cyclic t u):=inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private theorem finite_alignment : ∀(s : Fin 9) (r : Bool),∃(ph : Fin 3) (c : Fin 3→Fin 3),
    Function.Injective c ∧ (collar ph).all (fun t=>decide (∃j : Fin 13,
      cyclic (image (mapId s r c) r t) (reference j)))=true:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=9) (T : Marking M P hk 3 3)
local notation "D" => M.diagram

def loc (v : ℕ) : Fin M.diagram.m:=if v<9 then S M P hk T (v:Fin 9) else T.site (v-9:ℕ)

private theorem shell_loc (j : Fin 9) : loc M P hk T j.val=S M P hk T j:=by simp [loc,j.isLt]
private theorem deep_loc (j : Fin 3) : loc M P hk T (9+j.val)=T.site j:=by
  simp [loc,show ¬9+j.val<9 by omega]

private theorem reference_at (j : Fin 13) : let t:=reference j
    paid M (loc M P hk T t.1) (loc M P hk T t.2.1) (loc M P hk T t.2.2) := by
  fin_cases j
  · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells.rim M P hk T 0
  · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells.rim M P hk T 1
  · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells.rim M P hk T 2
  · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells.rim M P hk T 3
  · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells.rim M P hk T 4
  · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells.rim M P hk T 5
  · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells.rim M P hk T 6
  · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells.rim M P hk T 7
  · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells.rim M P hk T 8
  · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells.seam M P hk T 0
  · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells.seam M P hk T 1
  · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells.seam M P hk T 2
  · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells.center M P hk T

theorem rotate {a b c : Fin M.diagram.m} (p : paid M a b c) : paid M b c a:=by
  obtain ⟨F⟩:=p
  have three:=F.face.card
  rw [F.labels] at three
  have ca : c≠a:=by
    intro eq
    rw [eq,show ({a,b,a}:Finset _)={a,b} by ext z;simp [or_comm]] at three
    have bound : ({a,b}:Finset _).card≤2:=Finset.card_le_two
    omega
  have cb : c≠b:=by
    intro eq
    rw [eq,show ({a,b,b}:Finset _)={a,b} by ext z;simp] at three
    have bound : ({a,b}:Finset _).card≤2:=Finset.card_le_two
    omega
  exact ⟨⟨F.face,by rw [F.labels];ext z;simp [or_left_comm,or_comm],
    (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan.turn D F.oriented (by rw [F.labels];simp) ca cb).1⟩⟩

/-- All thirteen signed triangles of the restored source can be read at either
orientation of the physical parent. The color permutation acts only on the three
deep sites of the original marking. -/
theorem aligned (i : Fin P.size) (r : Bool) :
    ∃(ph : Fin 3) (c : Fin 3→Fin 3),Function.Injective c ∧
      let s:=i.cast hk-T.base.cast hk
      let f:=fun v=>loc M P hk T (mapId s r c v)
      (∀t∈collar ph,if r then paid M (f t.2.1) (f t.1) (f t.2.2) else paid M (f t.1) (f t.2.1) (f t.2.2)) ∧
      (∀j : Fin 9,f j.val=P.vertex ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePay.shifted (i.cast hk) r j).cast hk.symm)) ∧
      (∀j : Fin 3,f (9+j.val)=T.site (c j)) := by
  let s:=i.cast hk-T.base.cast hk
  obtain ⟨ph,c,inj,rows⟩:=finite_alignment s r
  refine ⟨ph,c,inj,?_,?_,?_⟩
  · intro t mem
    obtain ⟨j,hit⟩:=of_decide_eq_true (List.all_eq_true.mp rows t mem)
    have present:=reference_at M P hk T j
    let u:=image (mapId s r c) r t
    have result : paid M (loc M P hk T u.1) (loc M P hk T u.2.1) (loc M P hk T u.2.2):=by
      rcases hit with eq|eq|eq
      · change u=reference j at eq;rw [eq];exact present
      · change u=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror.turn (reference j) at eq;rw [eq];exact rotate M present
      · change u=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror.turn (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror.turn (reference j)) at eq;rw [eq];exact rotate M (rotate M present)
    cases r <;> exact result
  · intro j
    have sep:=j.isLt
    simp only [mapId,ite_eq_left sep,Fin.cast_val_eq_self,shell_loc,S,Classification.TwoFanTours.vertex,Classification.TwoFanTours.index,
      DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePay.shifted]
    apply congrArg P.vertex
    cases r <;> apply congrArg (fun t : Fin 9=>t.cast hk.symm) <;> dsimp [s] <;> abel
  · intro j
    simp [mapId,show ¬9+j.val<9 by omega,deep_loc]

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreChart
