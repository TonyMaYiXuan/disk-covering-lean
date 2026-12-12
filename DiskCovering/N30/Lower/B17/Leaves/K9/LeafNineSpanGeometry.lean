module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRingExit
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFourCaps

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSpanGeometry
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock Classification.EighteenFan.OuterPairs
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} (A : Leaf M p x) (V : Roles M.diagram (p:=p) (x:=x))
variable {k : ℕ} {i : Fin P.size} (B : Band M P V k i)

abbrev offset (j : ℕ) := V.l+V.q+V.r+DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.countWidth B.width j

private theorem step (j : Fin k) : offset M P V B (j.val+1)=offset M P V B j.val+B.width j:=by
  have h:=B15.PositiveCells.ShellFan.count_succ (List.ofFn B.width) (j:=j.val) (by simp)
  simp [offset,DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.countWidth,h,Nat.add_assoc]

private theorem mono {a b : ℕ} (h : a≤b) : offset M P V B a≤offset M P V B b:=by
  have eq:=congrArg List.sum (List.take_append_drop a ((List.ofFn B.width).take b))
  simp only [List.sum_append,List.take_take,min_eq_left h] at eq
  change _+(List.take a _).sum≤_+(List.take b _).sum
  omega

private theorem upper (j : Fin k) : offset M P V B j.val+B.width j≤17:=by
  have parent:=B.total
  have h:=mono M P V B (a:=j.val+1) (b:=k) (by omega)
  rw [step] at h
  simpa [offset,DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.countWidth,B15.Annulus.countBefore,List.take_of_length_le (by simp : (List.ofFn B.width).length≤k),parent] using h

private theorem later {j v : Fin k} (lt : j<v) : offset M P V B j.val+B.width j≤offset M P V B v.val:=by
  rw [←step];exact mono M P V B (by omega)

private theorem dis {a b r s : ℕ} (u : Fin M.diagram.B) (hb : M.diagram.B=17) (le : a+r≤b) (lim : b+s≤17) :
    Disjoint (steps D (path D u a) r) (steps D (path D u b) s):=by
  apply Finset.disjoint_left.mpr
  intro j m n
  obtain ⟨t,tr,jt⟩:=Finset.mem_image.mp m
  obtain ⟨v,vr,jv⟩:=Finset.mem_image.mp n
  have ht:=Finset.mem_range.mp tr
  have hv:=Finset.mem_range.mp vr
  have add (a b : ℕ) : path D (path D u a) b=path D u (a+b):=by
    unfold path;rw [add_comm a b,Function.iterate_add_apply]
  have eq:=path_injOn D u (k:=17) (by omega) (Finset.mem_range.mpr (by omega : a+t<17))
    (Finset.mem_range.mpr (by omega : b+v<17)) ((add a t).symm.trans (jt.trans (jv.symm.trans (add b v))))
  omega

private theorem ear_start {f g : M.diagram.Face} {u v : Fin M.diagram.B} (hb : M.diagram.B=17) (a : Ear D f u) (b : Ear D g v)
    (same : Classification.BoundaryFacePrices.face D u=Classification.BoundaryFacePrices.face D v) : u=v:=by
  have tr:=triple D a.same.symm
  rcases repeat_indices D tr same.symm with eq|atNext
  · exact eq.symm
  have index:=repeat_indices D tr (b.same.trans same.symm)
  rw [atNext] at index
  have one:=path_step D u 0
  have two : path D u 2=N D (N D u):=by rw [path_step D u 1,one]; rfl
  have inj:=path_injOn D u (k:=3) (by omega)
  rcases index with e|e
  · have impossible : (2:ℕ)=0:=inj (by decide) (by decide) (two.trans e)
    omega
  · have impossible : (2:ℕ)=1:=inj (by decide) (by decide) (two.trans (e.trans one.symm))
    omega

include A in
/-- Two positive bits anywhere in the original outside schedule necessarily address
the same receiver and the same offset. Zero-width receivers are allowed. -/
theorem one_mark {j v : Fin k} {t s : Fin 4} (one : (B.mask j).testBit t.val=true)
    (two : (B.mask v).testBit s.val=true) : j=v ∧ t=s:=by
  obtain ⟨tj,f,ef⟩:=B.markAt j t one
  obtain ⟨sv,g,eg⟩:=B.markAt v s two
  have endJ:=upper M P V B j
  have endV:=upper M P V B v
  let m:=V.l+V.q+V.r
  let a:=offset M P V B j.val+t.val
  let b:=offset M P V B v.val+s.val
  have ja : m≤a:=by dsimp [m,a,offset];omega
  have vb : m≤b:=by dsimp [m,b,offset];omega
  have ae : a+2≤17:=by dsimp [a];omega
  have be : b+2≤17:=by dsimp [b];omega
  have same:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFourCaps.parent_ears D A.leaf V A.boundary A.budget (M.diagram.rho_lt.trans radius_lt_upperRadius) ef eg
    (dis M (a:=0) V.a A.boundary (by simpa [m] using ja) ae)
    (dis M (a:=0) V.a A.boundary (by simpa [m] using vb) be)
  have root:=ear_start M A.boundary ef eg same
  change path D V.a a=path D V.a b at root
  have hb:=A.boundary
  have eq:=path_injOn D V.a (k:=17) (by omega) (Finset.mem_range.mpr (by omega : a<17))
    (Finset.mem_range.mpr (by omega : b<17)) root
  dsimp [a,b] at eq
  have both : j=v:=by
    rcases lt_trichotomy j v with lt|eq|gt
    · have close:=later M P V B lt;omega
    · exact eq
    · have close:=later M P V B gt;omega
  subst v;exact ⟨rfl,Fin.ext (by omega)⟩

include A in
theorem four_breaks {j : Fin k} (W : B.width j=4) (size : P.size=k+1) :
    V.l+V.q+V.r=2 ∧ (∀v : Fin k,B.width v=4 → j=v) ∧
    ∀v : Fin k,∀t : Fin 4,(B.mask v).testBit t.val=true → j=v:=by
  let O:=offset M P V B
  let atRim:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.advance M P i
  have receipt:=B.bridge j
  rw [W] at receipt
  obtain ⟨C,cc⟩:=receipt
  have root : (C.middle)=site M P i (j.val+1):=by exact cc
  have diff (u v : Fin k) (ne : u≠v) : site M P i (u.val+1)≠site M P i (v.val+1):=by
    intro eq
    have same:=B15.PositiveCells.ShellFan.shifted_inj M P i.val false (u:=u.val+1) (v:=v.val+1)
      (by have h:=u.isLt;omega) (by have h:=v.isLt;omega) (P.vertex.injective eq)
    exact ne (Fin.ext (by omega))
  have start : atRim 0=i:=by apply Fin.ext;change (0+i.val)%P.size=i.val;simp [Nat.mod_eq_of_lt i.isLt]
  have different : C.middle≠p:=by
    intro eq
    have same : atRim (j.val+1)=atRim 0:=P.vertex.injective (root.symm.trans (eq.trans ((congrArg P.vertex start).trans B.root).symm))
    have ff:=B15.PositiveCells.ShellFan.shifted_inj M P i.val false (by have h:=j.isLt;omega) (by omega) same
    omega
  have notLeaf : C.middle≠x:=by
    rw [root];intro eq;exact outside M A (eq ▸ (Finset.mem_inter.mp (P.vertex_mem _)).1)
  have wj:=upper M P V B j
  have atEnd : O j.val+4≤17:=by rw [W] at wj;exact wj
  have hu:=M.diagram.rho_lt.trans radius_lt_upperRadius
  have first : V.l+V.q+V.r=2:=by
    have short:=V.small;have q:=V.leafSpan
    by_contra neq
    exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFourCaps.parent_three_four D A.leaf V C A.boundary A.budget hu (by change V.l+V.q+V.r=3;omega)
      different notLeaf (dis M (a:=0) V.a A.boundary (by dsimp only [DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFourCaps.total,O,offset];omega) atEnd)
  refine ⟨first,?_,?_⟩
  · intro v same
    by_contra ne
    have second:=B.bridge v
    rw [same] at second
    obtain ⟨Q,qv⟩:=second
    have distinct : C.middle≠Q.middle:=by rw [root,qv];exact diff j v ne
    have huntil:=upper M P V B v;rw [same] at huntil
    apply DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFourCaps.two_four D C Q A.boundary A.budget hu distinct
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact dis M V.a A.boundary (by simpa [W] using later M P V B lt) huntil
    · exact (dis M V.a A.boundary (by simpa [same] using later M P V B gt) atEnd).symm
  · intro v t chosen
    by_contra ne
    obtain ⟨bounded,f,mark⟩:=B.markAt v t chosen
    have ve:=upper M P V B v
    apply DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFourCaps.four_ear D C f mark A.boundary A.budget hu
    rcases lt_or_gt_of_ne ne with lt|gt
    · have mid:=later M P V B lt
      dsimp only [O,offset] at mid ve atEnd ⊢
      exact dis M V.a A.boundary (by rw [W] at mid;omega) (by omega)
    · have mid:=later M P V B gt
      dsimp only [O,offset] at mid ve atEnd ⊢
      exact (dis M V.a A.boundary (by omega) atEnd).symm

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSpanGeometry
