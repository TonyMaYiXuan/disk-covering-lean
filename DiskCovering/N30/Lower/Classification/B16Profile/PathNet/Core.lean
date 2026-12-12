module

public import DiskCovering.N30.Lower.Classification.B16Profile.FanTrace

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim
open scoped Classical
noncomputable section

def colour (s : Fin 3) (i : Fin 10) : Fin 3 :=
  if i.val<4 then 0 else if i.val<4+s.val then 1 else if i.val<8+s.val then 2 else 1

def junction (s : Fin 3) (j : Fin 4) : Fin 10 :=
  if j=0 then 0 else if j=1 then 4 else if j=2 then ⟨4+s.val,by omega⟩
  else ⟨(8+s.val)%10,by omega⟩

def leaf (j : Fin 4) : Fin 3 := if j.val<2 then 0 else 2

private theorem rotation (b i : Fin 10) : rotateAt b i=b+i := by
  apply Fin.ext
  simp only [rotateAt,finRotate_iterate_val,Fin.val_add]

private theorem offsets : ∀ k : Fin 10,
    (∀ i : Fin 10,i.val<4 → 4≤(i-k).val) → ∃ s : Fin 3,k.val=4+s.val := by decide +kernel

private theorem table : ∀ (k : Fin 10) (s : Fin 3),k.val=4+s.val → ∀ i : Fin 10,
    (colour s i=0 ↔ i.val<4) ∧ (colour s i=2 ↔ (i-k).val<4) := by decide +kernel

private theorem steps : ∀ b i : Fin 10,b+finRotate 10 i=finRotate 10 (b+i) := by decide +kernel

private theorem borders : ∀ (s : Fin 3) (j : Fin 4),
    let a:=(finRotate 10).symm (junction s j)
    (colour s a=leaf j ∧ colour s (junction s j)≠leaf j) ∨
    (colour s a≠leaf j ∧ colour s (junction s j)=leaf j) := by decide +kernel

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

structure OrientedRim where
  edge : Fin 10→Fin P.size
  bij : Function.Bijective edge
  step : ∀ i,edge (finRotate 10 i)=finRotate P.size (edge i)

/-- The ten original shell edges in positive rim order, the two length-four leaf
fans, and the two remaining middle faces split at an arbitrary offset. Both
junction triangles remain present when the two leaf fans meet at one site. -/
structure Core where
  split : Fin 3
  edge : Fin 10→Fin P.size
  bij : Function.Bijective edge
  step : ∀ i,edge (finRotate 10 i)=finRotate P.size (edge i)
  deep : Fin 3→Fin M.diagram.m
  dss : ∀ i,(P.insideFace (edge i)).val={P.vertex (edge i),P.vertex (edge (finRotate 10 i)),deep (colour split i)}
  dds : ∀ j,∃ f : M.diagram.Face,
    f.val={deep (leaf j),deep 1,P.vertex (edge (junction split j))}

def Core.order (K : Core M P) : OrientedRim M P := ⟨K.edge,K.bij,K.step⟩

theorem core (hn : M.diagram.m=29) (hb : M.diagram.B=16) (whole : originalBlock M.root=Q M.diagram)
    (hk : P.size=10) (zero : shellTriangles M.diagram=∅) {x y z : Fin M.diagram.m}
    (Z : deepSites M.diagram.center={x,y,z}) (xz : x≠z)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (no : ¬VoronoiAdjacent M.diagram.center x z) (six : Six M) : Nonempty (Core M P) := by
  let D:=M.diagram
  have dx : x∈deepSites D.center:=by rw [Z]; simp
  have dy : y∈deepSites D.center:=by rw [Z]; simp
  have dz : z∈deepSites D.center:=by rw [Z]; simp
  obtain ⟨W⟩:=exists_word M P hn hb whole hk
  have nt : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P=∅:=Finset.card_eq_zero.mp (by rw [(count M P hn hb whole hk).1,zero,Finset.card_empty])
  have tour10 : Nonempty (Tour (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P) 10):=by simpa only [zero,Finset.card_empty,Nat.sub_zero] using tour M P hn hb whole hk
  obtain ⟨T⟩:=tour10
  have trace:=path_trace M P W T hn hb whole hk (Or.inr rfl) dx dy dz xy yz xz no
  obtain ⟨b,hbnd⟩:=trace.left
  obtain ⟨c,hcnd⟩:=trace.right
  let a:=fun i=>W.apex (index T i)
  have left (i : Fin 10) : a (b+i)=x ↔ i.val<4:=by simpa only [rotation,six x dx] using hbnd i
  have right (i : Fin 10) : a (c+i)=z ↔ i.val<4:=by simpa only [rotation,six z dz] using hcnd i
  let k:=c-b
  have reach (i : Fin 10) : c+(i-k)=b+i:=by dsimp only [k]; abel
  have zz (i : Fin 10) : a (b+i)=z ↔ (i-k).val<4:=by rw [←reach i]; exact right _
  obtain ⟨s,hs⟩:=offsets k (fun i low=>Nat.le_of_not_gt (fun overlap=>xz (((left i).mpr low).symm.trans ((zz i).mpr overlap))))
  let name:=fun j : Fin 3=>if j=0 then x else if j=1 then y else z
  have name_inj : Function.Injective name:=by
    intro i j; fin_cases i <;> fin_cases j <;> simp [name,xy.1,xy.1.symm,xz,xz.symm,yz.1,yz.1.symm]
  have named (i : Fin 10) : a (b+i)=name (colour s i):=by
    have v:=W.depth (index T (b+i))
    rw [Z,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at v
    change a (b+i)=x ∨ a (b+i)=y ∨ a (b+i)=z at v
    have X:=(table k s hs i).1.trans (left i).symm
    have ZZ:=(table k s hs i).2.trans (zz i).symm
    rcases v with v|v|v
    · rw [X.mpr v]; exact v
    · have e : colour s i=1:=by
        have h0 : colour s i≠0:=fun h=>xy.1 ((X.mp h).symm.trans v)
        have h2 : colour s i≠2:=fun h=>yz.1 (v.symm.trans (ZZ.mp h))
        have n:=(colour s i).isLt
        apply Fin.ext
        have n0 : (colour s i).val≠0:=fun h=>h0 (Fin.ext h)
        have n2 : (colour s i).val≠2:=fun h=>h2 (Fin.ext h)
        change (colour s i).val=1
        omega
      rw [e]; exact v
    · rw [ZZ.mpr v]; exact v
  let e:=fun i : Fin 10=>T.site (b+i)
  have site_bij : Function.Bijective T.site:=⟨T.inj,fun v=>(T.covered v).mp (by rw [nt]; simp)⟩
  have shift_bij : Function.Bijective (fun i : Fin 10=>b+i):=by
    exact (show (fun i : Fin 10=>b+i)=rotateAt b from funext fun i=>(rotation b i).symm) ▸ rotateAt_bijective b
  have ste (i : Fin 10) : e (finRotate 10 i)=finRotate P.size (e i):=by
    change T.site (b+finRotate 10 i)=_
    rw [steps,←T.next]; simp only [advance,nt,Finset.notMem_empty,ite_false,e]
  refine ⟨⟨s,e,site_bij.comp shift_bij,ste,name,?_,?_⟩⟩
  · intro i
    have reg:=W.regular (index T (b+i)) (Finset.eq_empty_iff_forall_notMem.mp nt _)
    have act:=consecutive W T (b+i)
    rw [reg] at act
    simpa only [e,index,steps,a] using act.trans (congrArg (fun d=>({P.vertex (T.site (b+i)),P.vertex (T.site (finRotate 10 (b+i))),d}:Finset _)) (named i))
  · intro j
    let u:=(finRotate 10).symm (junction s j)
    have nxt : finRotate 10 (b+u)=b+junction s j:=by rw [←steps]; simp [u]
    have ch:=borders s j
    have atLeaf (i : Fin 10) : a (b+i)=name (leaf j) ↔ colour s i=leaf j:=by rw [named,name_inj.eq_iff]
    have hborder : b+u∈border W T (name (leaf j)):=by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change (a (b+u)=_ ∧ a (finRotate 10 (b+u))≠_) ∨ (a (b+u)≠_ ∧ a (finRotate 10 (b+u))=_)
      simp only [nxt,ne_eq,atLeaf]
      exact ch
    by_cases hj : j.val<2
    · have lx : name (leaf j)=x:=by simp [name,leaf,hj]
      have hy1 : name 1=y:=by simp [name]
      rw [lx] at hborder
      simpa only [lx,hy1,nxt,e] using trace.leftPort (b+u) hborder
    · have lz : name (leaf j)=z:=by simp [name,leaf,hj]
      have hy1 : name 1=y:=by simp [name]
      rw [lz] at hborder
      simpa only [lz,hy1,nxt,e] using trace.rightPort (b+u) hborder

end
end DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile
