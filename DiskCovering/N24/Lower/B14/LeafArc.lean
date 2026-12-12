module

public import DiskCovering.N24.Lower.B14.LeafChart

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafArc
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N24.Lower.B14.OwnerFan DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R)

theorem middle_face (hb : D.B=14) {e : Fin D.B} (ear : Ear D e) :
    ∃ f : D.Face,f.val={D.boundary.owner e,D.boundary.owner (D.boundary.next e),
      D.boundary.owner (D.boundary.next (D.boundary.next e))} ∧
      ∀ g : D.Face,D.boundary.owner (D.boundary.next e)∈g.val → g=f := by
  obtain ⟨f,shape⟩ := ear
  let m := D.boundary.next e
  let P := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.outer D.boundary D.normalizedCover D.rho_half m
  let z : Fin P.length := ⟨0,by have:=P.length_ge_two;omega⟩
  let l : Fin P.length := ⟨P.length-1,by have:=P.length_ge_two;omega⟩
  have prev : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev D.boundary m=e := by
    apply D.boundary.next_injective;exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.next_prev _ _
  have pz : P.vertex z=D.boundary.owner (D.boundary.next m) := P.first_eq
  have pl : P.vertex l=D.boundary.owner e := P.last_eq.trans (congrArg D.boundary.owner prev)
  have ownZ : P.vertex z≠D.boundary.owner m := by
    rw [pz]; exact D.owner_injective.ne (D.boundary.next_ne_self (show 2≤D.B by omega) m)
  have ownL : P.vertex l≠D.boundary.owner m := by
    rw [pl];exact D.owner_injective.ne (D.boundary.next_ne_self (show 2≤D.B by omega) e).symm
  obtain ⟨i,eq⟩ := P.face_complete f trivial (by rw [shape];simp [m])
  let a : Fin P.length := ⟨i.val,by have:=i.isLt;omega⟩
  let b : Fin P.length := ⟨i.val+1,by have:=i.isLt;omega⟩
  have vertices : f.val={D.boundary.owner m,P.vertex a,P.vertex b} := eq ▸ P.face_vertices i
  have inside {u : Fin P.length} (real : P.vertex u∈f.val) (external : P.vertex u≠D.boundary.owner m) :
      u=a ∨ u=b := by
    rw [vertices] at real
    have ha := (Finset.mem_insert.mp real).resolve_left external
    rcases Finset.mem_insert.mp ha with x|y
    · exact Or.inl (P.vertex.injective x)
    · exact Or.inr (P.vertex.injective (Finset.mem_singleton.mp y))
  have front := inside (u:=z) (by rw [pz,shape];simp [m]) ownZ
  have last := inside (u:=l) (by rw [pl,shape];simp) ownL
  have non : 2≤P.length := P.length_ge_two
  have inc {x y : Fin P.length} (eq : x=y) : x.val=y.val := congrArg Fin.val eq
  have len : P.length=2 := by
    rcases front with x|x <;> rcases last with y|y <;>
      have X:=inc x <;> have Y:=inc y <;> dsimp [a,b,z,l] at X Y <;> omega
  refine ⟨f,shape,?_⟩
  intro g gm
  obtain ⟨j,G⟩ := P.face_complete g trivial gm
  have same : j=i := Fin.ext (by have:=i.isLt;have:=j.isLt;omega)
  exact G.symm.trans ((congrArg P.face same).trans eq)

/-- No SOO or IIO triangle can use the ear's middle owner, even as its
first or last guard. This follows from the complete original boundary star. -/
theorem middle_absent (hb : D.B=14) {e : Fin D.B} (ear : Ear D e)
    (v : Fin D.m) (inside : v∈interiorSites D.center) (f : D.Face) (vf : v∈f.val) :
    D.boundary.owner (D.boundary.next e)∉f.val := by
  obtain ⟨earFace,shape,only⟩ := middle_face D hb ear
  intro m
  rw [only f m,shape] at vf
  rcases Finset.mem_insert.mp vf with eq | pair
  · exact mem_interiorSites.mp inside (eq.symm ▸ D.boundary.owner_boundary _)
  rcases Finset.mem_insert.mp pair with eq | last
  · exact mem_interiorSites.mp inside (eq.symm ▸ D.boundary.owner_boundary _)
  · exact mem_interiorSites.mp inside ((Finset.mem_singleton.mp last).symm ▸ D.boundary.owner_boundary _)

/-- An ordered strip of true SOO faces, with the two original owners at
its ends. Each skip is backed by the same actual three-owner ear. -/
structure Path (v : Fin D.m) (u w : Fin D.B) (n : ℕ) where
  atSite : Fin (n+1) → Fin D.B
  first : atSite 0=u
  last : atSite (Fin.last n)=w
  steps : ∀ i : Fin n,
    (D.boundary.next (atSite i.castSucc)=atSite i.succ ∨
      (D.boundary.next (D.boundary.next (atSite i.castSucc))=atSite i.succ ∧ Ear D (atSite i.castSucc))) ∧
    ∃ f : D.Face,f.val={v,D.boundary.owner (atSite i.castSucc),D.boundary.owner (atSite i.succ)}

structure Split (v a : Fin D.m) (u w : Fin D.B) (root leaf : ℕ) where
  before : ℕ
  after : ℕ
  adds : before+after=root
  enter : Fin D.B
  leave : Fin D.B
  left : Path D v u enter before
  detour : Path D a enter leave leaf
  right : Path D v leave w after
  bridge₁ : ∃ f : D.Face,f.val={a,v,D.boundary.owner enter}
  bridge₂ : ∃ f : D.Face,f.val={a,v,D.boundary.owner leave}

theorem ordinary_path (C : CentralGeometry D) (s : Fin C.rim.size)
    (o : Fin ((star D C s).length-2)→Fin D.B)
    (labels : ∀ j,D.boundary.owner (o j)=(star D C s).vertex (midIndex D C s j))
    (ord : OrderedFan D C s o) : Nonempty (Path D (C.rim.vertex s)
      (guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim s)) (guard D C s) ((star D C s).length-3)) := by
  let P := star D C s
  let n := P.length-3
  have low := (end_supports D C s).1
  have size : n+1=P.length-2 := by dsimp [n,P];omega
  let p (j : Fin (n+1)) := o (j.cast size)
  obtain ⟨b,win,inc,step,first,last⟩ := ord
  refine ⟨⟨p,first _ rfl,last _ (by change n+1=P.length-2;omega),?_⟩⟩
  intro j
  refine ⟨step _ _ rfl,?_⟩
  let t : Fin (P.length-1) := ⟨j.val+1,by have h : j.val < P.length-3 := j.isLt; omega⟩
  refine ⟨P.face t,?_⟩
  dsimp only [p]
  rw [labels,labels]
  exact P.face_vertices t

def nextLive (mid x : Fin D.B) : Fin D.B :=
  if D.boundary.next x=mid then D.boundary.next mid else D.boundary.next x

theorem next_live_injective (mid : Fin D.B) {a b : Fin D.B} (an : a≠mid) (bn : b≠mid)
    (eq : nextLive D mid a=nextLive D mid b) : a=b := by
  unfold nextLive at eq
  split_ifs at eq with x y
  · exact D.boundary.next_injective (x.trans y.symm)
  · exact False.elim (bn (D.boundary.next_injective eq).symm)
  · exact False.elim (an (D.boundary.next_injective eq))
  · exact D.boundary.next_injective eq

theorem path_step (hR : R≤comparisonRadius) (hb : D.B=14) {e : Fin D.B} (ear : Ear D e)
    {v : Fin D.m} (inside : v∈interiorSites D.center) {u w : Fin D.B} {n : ℕ} (A : Path D v u w n)
    (i : Fin n) : nextLive D (D.boundary.next e) (A.atSite i.castSucc)=A.atSite i.succ := by
  obtain ⟨step,f,F⟩ := A.steps i
  have off : A.atSite i.succ≠D.boundary.next e := fun eq=>middle_absent D hb ear v inside f
    (by rw [F];simp) (by rw [F,←eq];simp)
  rcases step with ordinary|cut
  · simp [nextLive,ordinary,off]
  · have same := unique_ear D hR hb cut.2 ear
    unfold nextLive
    have step := congrArg D.boundary.next same
    rw [ite_eq_left step]
    rw [step] at cut
    exact cut.1

end
end DiskCovering.N24.Lower.B14.LeafArc
