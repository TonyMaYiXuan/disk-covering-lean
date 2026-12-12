module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRunCells
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRealFlanks

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} (A : Leaf M p x) (V : Roles M.diagram (p:=p) (x:=x))

abbrev paid (a b c : Fin M.diagram.m) := Nonempty (Cell D a b c)
abbrev site (i : Fin P.size) (j : ℕ) := P.vertex (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.advance M P i j)
abbrev owner (j : ℕ) := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePorts.owner M V j

def atom (O : ℕ→Fin M.diagram.m) (s : Fin M.diagram.m) (mask t : ℕ) : Prop :=
  if mask.testBit t then paid M (O t) (O (t+1)) (O (t+2))
  else if 0<t ∧ mask.testBit (t-1) then paid M (O (t-1)) (O (t+1)) s
  else paid M (O t) (O (t+1)) s

/-- The arrays describe the connected exterior of the chosen original rim. The
same actual site occurs on the two parent arcs. For each marked step the OOO
and its mixed mate are separate positive original faces. -/
structure Band (k : ℕ) (i : Fin P.size) where
  width : Fin k→ℕ
  mask : Fin k→ℕ
  leafMask : ℕ
  root : P.vertex i=p
  widths : ∀j,width j≤4
  total : V.l+V.q+V.r+(List.ofFn width).sum=17
  «prefix» : ∀t<V.l,paid M (owner M V t) (owner M V (t+1)) p
  leaf : ∀t<V.q,atom M (fun a=>owner M V (V.l+a)) x leafMask t
  degree : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center x).card=2+V.q-(if leafMask=0 then 0 else 1)
  leafKind : (V.q=2 ∧ leafMask=0) ∨ (V.q=3 ∧ (leafMask=0 ∨ leafMask=1 ∨ leafMask=2))
  suffix : ∀t<V.r,paid M (owner M V (V.l+V.q+t)) (owner M V (V.l+V.q+t+1)) p
  enter : paid M p (owner M V V.l) x
  leave : paid M x (owner M V (V.l+V.q)) p
  body : ∀j : Fin k,∀t<width j,atom M
    (fun a=>owner M V (V.l+V.q+V.r+DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.countWidth width j.val+a))
    (site M P i (j.val+1)) (mask j) t
  rim : ∀j≤k,paid M (site M P i j)
    (owner M V (V.l+V.q+V.r+DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.countWidth width j)) (site M P i (j+1))
  close : site M P i (k+1)=p
  maskBound : ∀j,mask j<16
  markAt : ∀j (t : Fin 4),(mask j).testBit t.val=true → t.val+2≤width j ∧
    ∃f : M.diagram.Face,Ear D f (path D V.a (V.l+V.q+V.r+DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.countWidth width j.val+t.val))
  bridge : ∀j : Fin k,∃C : Bridge D (path D V.a (V.l+V.q+V.r+DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.countWidth width j.val))
    (path D (path D V.a (V.l+V.q+V.r+DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.countWidth width j.val)) (width j)),C.middle=site M P i (j.val+1)

private theorem path_add (s : Fin M.diagram.B) (a b : ℕ) : path D (path D s a) b=path D s (a+b) := by
  unfold path;rw [add_comm a b,Function.iterate_add_apply]

include A in
private theorem single {s : ℕ} (bound : s+1≤V.l+V.q+V.r) (side : s+1≤V.l ∨ V.l+V.q≤s) :
    paid M (owner M V s) (owner M V (s+1)) p := by
  obtain ⟨f,fl,edge,_⟩:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePorts.ordinary M A V bound side
  have po (t : ℕ) : owner M V t≠p:=fun e=>(Finset.mem_sdiff.mp A.leaf.parent_mem).2 (e ▸ M.diagram.boundary.owner_boundary _)
  have ap : owner M V (s+1)≠owner M V s:=by
    have eq:=congrArg M.diagram.boundary.owner (path_step D V.a s)
    change owner M V (s+1)=O D (N D (path D V.a s)) at eq
    rw [eq];exact (boundary_labels D _).2.2.symm
  exact ⟨⟨f,fl,(turn D edge (by rw [fl];simp) (po _) ap).1⟩⟩

include A in
private theorem pendant :
    ∃m,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center x).card=2+V.q-(if m=0 then 0 else 1) ∧
      ((V.q=2 ∧ m=0) ∨ (V.q=3 ∧ (m=0 ∨ m=1 ∨ m=2))) ∧
      ∀t<V.q,atom M (fun a=>owner M V (V.l+a)) x m t := by
  rcases DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePendant.priced_faces D A.leaf V A.boundary with ⟨q,d,one,two⟩|⟨q,d,one,two,three⟩|
      ⟨q,d,one,pure,mixed⟩|⟨q,d,⟨pure,mixed⟩,three⟩
  · refine ⟨0,by simp [d,q],Or.inl ⟨q,rfl⟩,?_⟩
    intro t lt
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> first | exact one | exact two
  · refine ⟨0,by simp [d,q],Or.inr ⟨q,Or.inl rfl⟩,?_⟩
    intro t lt
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl <;> first | exact one | exact two | exact three
  · refine ⟨2,by simp [d,q],Or.inr ⟨q,Or.inr (Or.inr rfl)⟩,?_⟩
    intro t lt
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl <;> first | exact one | exact pure | exact mixed
  · refine ⟨1,by simp [d,q],Or.inr ⟨q,Or.inr (Or.inl rfl)⟩,?_⟩
    intro t lt
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl <;> first | exact pure | exact mixed | exact three

include A in
theorem original {k : ℕ} (size : P.size=k+1) (i : Fin P.size) (ip : P.vertex i=p) :
    Nonempty (Band M P V k i) := by
  let Q:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.advance M P i
  have next (j : ℕ) : Q (j+1)=finRotate P.size (Q j):=B15.PositiveCells.ShellFan.shifted_step M P i.val false j
  have prior (j : ℕ) : previous P (Q (j+1))=Q j:=by rw [next,previous,Equiv.symm_apply_apply]
  have beginAt : Q 0=i:=by apply Fin.ext;change (0+i.val)%P.size=i.val;simp [Nat.mod_eq_of_lt i.isLt]
  have ends : Q (k+1)=i:=by
    rw [←size];simpa only [Nat.zero_add] using (B15.PositiveCells.ShellFan.shifted_period M P i.val false 0).trans beginAt
  obtain ⟨w,w4,wt,data⟩:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.original M P A V size i ip
  choose ne widths phase using data
  let masks:=fun j : Fin k=>DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRunCells.mask M P A (Q (j.val+1)) (ne j)
  obtain ⟨m,degree,mk,leaf⟩:=pendant M A V
  obtain ⟨⟨f,fl,fe⟩,⟨g,gl,ge⟩⟩:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSides.wedges D A.leaf V A.boundary
  have xp:=A.leaf.spoke.1.symm
  have xo : x≠owner M V (V.l+V.q):=fun e=>(Finset.mem_sdiff.mp A.leaf.leaf_mem).2 (e ▸ M.diagram.boundary.owner_boundary _)
  refine ⟨⟨w,masks,m,ip,w4,wt,fun t h=>single M A V (by omega) (Or.inl (by omega)),leaf,degree,mk,
    fun t h=>single M A V (by omega) (Or.inr (by omega)),?_,?_,?_,?_,(congrArg P.vertex ends).trans ip,
    fun j=>DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRunCells.mask_bound M P A _ (ne j),?_,?_⟩⟩
  · exact ⟨⟨f,by rw [fl];ext z;simp [DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePendant.port,DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePendant.base,or_comm],fe⟩⟩
  · exact ⟨⟨g,by rw [gl];ext z;simp [DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePendant.port,DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePendant.base,or_comm,or_left_comm],
      (turn D ge (by rw [gl];simp) xo xp).2⟩⟩
  · intro j t lt
    have h:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRunCells.fan M P A (Q (j.val+1)) (ne j) t ((widths j) ▸ lt)
    have coords (s : ℕ) : DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRunCells.atOwner M P (Q (j.val+1)) s=
        owner M V (V.l+V.q+V.r+DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.countWidth w j.val+s):=by
      unfold DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRunCells.atOwner DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRunCells.root
      rw [prior,phase j,path_add]
    change atom M (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRunCells.atOwner M P (Q (j.val+1))) _ _ t at h
    rw [show DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRunCells.atOwner M P (Q (j.val+1))=_ from funext coords] at h
    exact h
  · intro j jb
    have straight : ∀j≤k,DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRun.support M P (Q j)=path D V.a (V.l+V.q+V.r+DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.countWidth w j):=by
      intro s smax
      by_cases lt:s<k
      · exact phase ⟨s,lt⟩
      · have sk : s=k:=by omega
        subst s
        have pre : Q k=previous P i:=by rw [←prior k,ends]
        rw [pre,(DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePorts.endpoints M P A V i ip).1]
        have sum : V.l+V.q+V.r+DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.countWidth w k=17:=by simpa [DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.countWidth,B15.Annulus.countBefore,List.take_of_length_le (by simp : (List.ofFn w).length≤k)] using wt
        rw [sum];apply Fin.ext;have v : V.a.val<17:=A.boundary ▸ V.a.isLt
        simp only [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,A.boundary];omega
    have port:=congrArg M.diagram.boundary.owner (straight j jb)
    rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq] at port
    refine ⟨⟨P.outsideFace (Q j),?_,?_⟩⟩
    · rw [P.outside_vertices,←next,port];ext z;simp [site,Q,owner,DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePorts.owner,or_comm,or_left_comm]
    · change (P.vertex (Q j),M.diagram.boundary.owner _)∈_
      rw [←port];exact (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePorts.rim M P (Q j)).1
  · intro j t on
    obtain ⟨bound,f,atJ⟩:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRunCells.marked_position M P A (Q (j.val+1)) (ne j) t on
    unfold DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRunCells.root at atJ
    rw [prior,phase j,path_add] at atJ
    exact ⟨(widths j).symm ▸ bound,f,atJ⟩
  · intro j
    have source:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRunCells.receiver M P A (Q (j.val+1)) (ne j)
    unfold DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRunCells.root at source
    rw [prior,phase j,←widths j] at source
    exact source

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand
