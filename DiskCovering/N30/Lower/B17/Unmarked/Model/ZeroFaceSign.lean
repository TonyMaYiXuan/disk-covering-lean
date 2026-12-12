module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineOriented
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFaceSign
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.Rod (orient)
open Rings.RingMesh DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open B16.StarFaceGeometry
open scoped Classical
noncomputable section
variable {k : ℕ} [NeZero k] {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k) (p : Motion k)
local notation "D" => M.diagram

def vertex (j : Fin k) := P.vertex (receiver hk p j)
def physical (j : Fin k):=Leaves.K9.LeafNineMount.mirror p.back (M.diagram.center (vertex M P hk p j))
def rimFace (j : Fin k):=P.outsideFace ((portEquiv p j).cast hk.symm)
def apex (j : Fin k):=P.support ((portEquiv p j).cast hk.symm)

theorem edges (j : Fin k) :
    let a:=vertex M P hk p j
    let b:=vertex M P hk p (j+1)
    (if p.back then (a,b) else (b,a))∈directedEdges (positiveTriangle (rimFace M P hk p j)):=by
  let i:=(portEquiv p j).cast hk.symm
  have e:=P.outside_edge i
  rw [←rim_step M P hk] at e
  cases rev:p.back
  · simpa [i,vertex,rimFace,receiver,Rings.RingMesh.Motion.site,portEquiv,site_equiv,rev,add_assoc] using e
  · have step:p.start-(j+1)+1=p.start-j:=by abel
    simpa [i,vertex,rimFace,receiver,Rings.RingMesh.Motion.site,portEquiv,site_equiv,rev,step] using e

theorem positive_original {f : M.diagram.Face} {a b c : Fin M.diagram.m} (e : (a,b)∈directedEdges (positiveTriangle f))
    (all : f.val={a,b,c}) : orient (M.diagram.center a) (M.diagram.center b) (M.diagram.center c)/2=M.diagram.rho^2*area f M.diagram.rho:=by
  have cd:=f.card
  have distinct:a≠c ∧ b≠c:=by
    constructor
    · rintro rfl
      rw [all] at cd
      have h:({a,b,a}:Finset _).card≤2:=by rw [show ({a,b,a}:Finset _)={a,b} by ext;simp [or_comm]];exact Finset.card_le_two
      omega
    · rintro rfl
      rw [all,show ({a,b,b}:Finset _)={a,b} by ext;simp] at cd
      have h:({a,b}:Finset _).card≤2:=Finset.card_le_two
      omega
  obtain ⟨_,_,af,bf,ab,_⟩:=directed_edge_owners M.diagram.normalizedCover f e
  have cf:c∈f.val:=by rw [all];simp
  have h:=Leaves.K9.LeafNineOriented.third_left D e cf distinct.1.symm distinct.2.symm
  rw [named_area af bf cf ab distinct.1 distinct.2,abs_of_pos h]
  field_simp [(Classification.OwnerAreaBudget.positive_radius D).ne']

private theorem flipped (a b c : Point) :
    orient (Leaves.K9.LeafNineMount.mirror true a) (Leaves.K9.LeafNineMount.mirror true b) (Leaves.K9.LeafNineMount.mirror true c)=orient b a c:=by
  dsimp [orient,Leaves.K9.LeafNineMount.mirror,cross,vsub];ring

theorem inside (j : Fin k) (f : M.diagram.Face) (inQ : f.val⊆originalBlock M.root) (c : Fin M.diagram.m)
    (labels : f.val={vertex M P hk p j,vertex M P hk p (j+1),c}) :
    orient (physical M P hk p j) (physical M P hk p (j+1)) (Leaves.K9.LeafNineMount.mirror p.back (M.diagram.center c))/2=
      M.diagram.rho^2*area f M.diagram.rho:=by
  let a:=vertex M P hk p j;let b:=vertex M P hk p (j+1)
  have notSame : f≠rimFace M P hk p j:=by
    intro eq
    exact P.outside_not_subset (originalBlock_subset M.root) _ (eq ▸ inQ)
  have av:a∈f.val:=by rw [labels];simp [a]
  have bv:b∈f.val:=by rw [labels];simp [b]
  have edge:=edges M P hk p j
  cases rev:p.back
  · simp only [rev,Bool.false_eq_true,ite_false] at edge
    have dir:=Leaves.K9.LeafNineFan.opposite D notSame.symm edge bv av
    simpa only [physical,rev,Leaves.K9.LeafNineMount.mirror,Bool.false_eq_true,ite_false,a,b] using
      positive_original M dir labels
  · simp only [rev,ite_true] at edge
    have dir:=Leaves.K9.LeafNineFan.opposite D notSame.symm edge av bv
    simp only [physical,rev,flipped]
    exact positive_original M dir (labels.trans (Finset.insert_comm _ _ _))

theorem outside (j : Fin k) :
    orient (physical M P hk p j) (Leaves.K9.LeafNineMount.mirror p.back (M.diagram.center (apex M P hk p j)))
      (physical M P hk p (j+1))/2=M.diagram.rho^2*area (rimFace M P hk p j) M.diagram.rho:=by
  let a:=vertex M P hk p j;let b:=vertex M P hk p (j+1);let c:=apex M P hk p j
  have edge:=edges M P hk p j
  have vals: (rimFace M P hk p j).val={a,b,c}:=by
    let u:=portEquiv p j
    have pair:=congrArg (Finset.image (fun j : Fin k=>P.vertex (j.cast hk.symm))) (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.across p j)
    have add:=congrArg (fun z : Finset (Fin M.diagram.m)=>z∪{c}) pair.symm
    rw [show rimFace M P hk p j=P.outsideFace (u.cast hk.symm) from rfl,P.outside_vertices]
    simpa only [a,b,c,vertex,apex,receiver,rim_step M P hk,Finset.image_insert,
      Finset.image_singleton,Finset.insert_union,Finset.singleton_union,u] using add
  cases rev:p.back
  · simp only [rev,Bool.false_eq_true,ite_false] at edge
    have h:=positive_original M edge (vals.trans (Finset.insert_comm _ _ _))
    simp only [physical,rev,Leaves.K9.LeafNineMount.mirror,Bool.false_eq_true,ite_false]
    calc _=orient (M.diagram.center b) (M.diagram.center a) (M.diagram.center c)/2:=by dsimp [a,b,c,orient,cross,vsub];ring
         _=_:=h
  · simp only [rev,ite_true] at edge
    have h:=positive_original M edge vals
    simp only [physical,rev,flipped]
    calc _=orient (M.diagram.center a) (M.diagram.center b) (M.diagram.center c)/2:=by dsimp [a,b,c,orient,cross,vsub];ring
         _=_:=h

theorem cap (a b c : Fin k) (f : M.diagram.Face) (inQ : f.val⊆originalBlock M.root)
    (labels : f.val={vertex M P hk p a,vertex M P hk p b,vertex M P hk p c})
    (boundary : b=a+1 ∨ c=b+1 ∨ a=c+1) :
    orient (physical M P hk p a) (physical M P hk p b) (physical M P hk p c)/2=M.diagram.rho^2*area f M.diagram.rho:=by
  rcases boundary with ab|bc|ca
  · subst b;exact inside M P hk p a f inQ _ labels
  · subst c
    have h:=inside M P hk p b f inQ (vertex M P hk p a) (by rw [labels];ext;simp [or_comm,or_left_comm])
    change orient (physical M P hk p b) (physical M P hk p (b+1)) (physical M P hk p a)/2=_ at h
    rwa [orient_rotate] at h
  · subst a
    have h:=inside M P hk p c f inQ (vertex M P hk p b) (by rw [labels];ext;simp [or_comm,or_left_comm,or_assoc])
    change orient (physical M P hk p c) (physical M P hk p (c+1)) (physical M P hk p b)/2=_ at h
    rw [orient_rotate (physical M P hk p c) (physical M P hk p (c+1)) (physical M P hk p b)]
    exact h

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFaceSign
