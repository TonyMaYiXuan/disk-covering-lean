module

public import DiskCovering.N28.Lower.B17.K10.PortBudget
public import DiskCovering.N28.Lower.B16.LowDegree.PortBalance

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K10.TenPortShape
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (cycle)
open DiskCovering.N28.Lower.B17.K10.TenChart DiskCovering.N28.Lower.B17.K10.TenOrientation
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Classification.ActualCentral B16.Classification.ActualCentral Classification.AnnularReading
open Classification.OneDeepPatch (chart)
open Geometry.Basic.OrthogonalPhase
open B16.LowDegree.ElevenShell.StarExclusion (triangleCap)

structure Spec where
  fixed : List Triple
  saving : ℚ
deriving Inhabited

def labels (f : Triple):List Node:=[f.1,f.2.1,f.2.2]
def pure (s : Spec):=s.fixed.filter (fun t=>(10:Node)∉corners t)
def base (s : Spec):=if s.fixed.any (fun t=>decide ((10:Node)∈corners t)) then 45 else 44
def idx (i : Node):Site:=DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.siteAt (34+i.val)
def cone (t : Triple):List Arc:=[⟨idx t.1,idx t.2.1,-1⟩,⟨idx t.2.1,idx t.2.2,-1⟩,⟨idx t.2.2,idx t.1,-1⟩]
def subtract (l : List Triple):=cycle 34 10++l.flatMap cone
def shift (s : Spec) (a : Site):=DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.siteAt (44+(a.val-base s))
def inherited (s : Spec) (g : Fin 10→Nat) (a c : Site):Prop:=
  c.val<44 ∧ ((a.val<17 ∧ Classification.AnnularRodRows.rod 17 g a c) ∨
   (base s≤a.val ∧ a.val<base s+27 ∧ Classification.AnnularRodRows.rod 17 g (shift s a) c))
instance (s : Spec) (g : Fin 10→Nat) (a c : Site) : Decidable (inherited s g a c):=by unfold inherited; infer_instance
def localLeg (s : Spec) (a c : Site):=decide (base s+27≤a.val) &&
  (s.fixed[a.val-(base s+27)]?).any (fun t=>(labels t).any fun i=>decide (idx i=c))
def shape (s : Spec) (g : Fin 10→Nat):Charge→Bool
 | .rod a c _ l=>decide (l=1) && (decide (inherited s g a c) || localLeg s a c)
 | .upperArea as _ c=>decide
    ((as=cycle 17 17 ∧ c=37*triangleCap-s.saving) ∨
     (as=cycle 34 10 ∧ c=10*triangleCap-s.saving) ∨
     (as=subtract (pure s) ∧ c=(10-((pure s).length:ℚ))*triangleCap-s.saving) ∨
     (as=subtract s.fixed ∧ c=(10-(s.fixed.length:ℚ))*triangleCap))
 | q=>Classification.AnnularRodRows.test 17 g q

def usable (X : Finset Tile) (s : Spec):Prop:=
  (s.fixed.map corners).Nodup ∧ ∀ t∈s.fixed,corners t∈X ∧ form (corners t)=t
instance (X : Finset Tile) (s : Spec):Decidable (usable X s):=by unfold usable; infer_instance

noncomputable section
open scoped Classical BigOperators
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} {r : Bool}
variable (S : Reading 10 A.rim.size r) (O : Reading 17 C.count r) (D : deepSites d={A.root.val})
variable (s : Spec)
def assignment (i : Site) : Point:=
  if i.val<44 then Classification.AnnularRodRows.point A S O i
  else if i.val<base s then reflected r (d A.root.val)
  else if i.val<base s+27 then Classification.AnnularRodRows.point A S O (shift s i)
  else match s.fixed[i.val-(base s+27)]? with
    | some t=>if h:corners t∈(chart S D).patch then reflected r (original S D h).witness else (0,0)
    | none=>(0,0)

theorem low (i : Site) (h:i.val<44):assignment S O D s i=Classification.AnnularRodRows.point A S O i:=by simp [assignment,h]

theorem at_node {t : Triple} (ht:t∈s.fixed) {i : Node} (inside:i∈labels t) :
    assignment S O D s (idx i)=DiskCovering.N28.Lower.B17.K10.TenOrientation.point S D i :=by
  have wi : 34+i.val<86:=by have:=i.isLt; omega
  have ix : (idx i).val=34+i.val:=by simp [idx,DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.siteAt,Fin.ofNat,Nat.mod_eq_of_lt wi]
  by_cases sh:i.val<10
  · have onRim:=Classification.AnnularRodRows.rim A S O (by decide) (⟨i.val,sh⟩:Fin 10)
    rw [low S O D s _ (by omega)]
    have ie : i=DiskCovering.N28.Lower.B17.K10.TenChart.shell ⟨i.val,sh⟩:=Fin.ext rfl
    change Classification.AnnularRodRows.point A S O (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.siteAt (34+i.val))=_
    rw [onRim]
    change reflected r (d (Classification.OneDeepPatch.label A S ⟨i.val,sh⟩))=_
    change _ = reflected r (d ((chart S D).node i))
    conv_rhs => rw [ie, DiskCovering.N28.Lower.B17.K10.TenChart.onShell]
  · have eq:i=10:=Fin.ext (by have:=i.isLt; change i.val=10; omega)
    subst i
    have deep : s.fixed.any (fun t=>decide ((10:Node)∈corners t))=true:=by
      apply List.any_eq_true.mpr
      exact ⟨t,ht,decide_eq_true (by simpa [corners,labels] using inside)⟩
    change _ = reflected r (d ((chart S D).node 10))
    simp [assignment,idx,DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.siteAt,base,deep,chart]

theorem physical_leg (hn : NormalizedCover d upperRadius) (H : Faces A S O)
    (U : usable (chart S D).patch s) (a c : Site) (q : inherited s (fun i=>A.advance (S.map i)) a c ∨ localLeg s a c=true) :
    sqDist (assignment S O D s a) (assignment S O D s c)≤upperRadius^2 :=by
  rcases q with old|ext
  · obtain ⟨small,head|tail⟩:=old
    · rw [low S O D s _ (by omega),low S O D s _ small]
      exact Classification.AnnularRodRows.leg A S O H hn a c head.2
    · obtain ⟨lo,hi,paid⟩:=tail
      have b:44≤base s:=by unfold base; split <;> decide
      rw [low S O D s _ small,show assignment S O D s a=Classification.AnnularRodRows.point A S O (shift s a) by
        simp [assignment,show ¬a.val<44 by omega,not_lt.mpr lo,hi]]
      exact Classification.AnnularRodRows.leg A S O H hn _ _ paid
  · obtain ⟨wide,selected⟩:=Bool.and_eq_true_iff.mp ext
    have va:=of_decide_eq_true wide
    cases id:s.fixed[a.val-(base s+27)]? with
    | none=>simp [id] at selected
    | some t=>
      have ht:=List.mem_of_getElem? id
      have inp:corners t∈(chart S D).patch:=(U.2 t ht).1
      have chosen : assignment S O D s a=reflected r (original S D inp).witness:=by
        have bb:44≤base s:=by unfold base; split <;> decide
        simp [assignment,show ¬a.val<44 by omega,show ¬a.val<base s by omega,not_lt.mpr va,id,inp]
      obtain ⟨i,hi,e⟩:=List.any_eq_true.mp (by simpa only [id,Option.any_some] using selected)
      obtain rfl:=of_decide_eq_true (p:=idx i=c) e
      rw [chosen, at_node S O D s ht hi]
      change sqDist (reflected r (original S D inp).witness) (reflected r (d ((chart S D).node i))) ≤ _
      rw [reflected_distance]
      apply cell_distance_le hn.covering
      apply (original S D inp).witness_mem hn.no_three_collinear
      exact Finset.mem_map.mpr ⟨i,by simpa [labels,corners] using hi,rfl⟩

end
end DiskCovering.N28.Lower.B17.K10.TenPortShape
