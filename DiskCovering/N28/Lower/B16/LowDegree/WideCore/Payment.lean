module

public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.Eleven

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.Payment
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Classification.OneDeepPatch Geometry.Basic.OrthogonalPhase
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus.Weak DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.CentralPorts DiskCovering.N28.Lower.B16.LowDegree.MarkedRing

structure Triple where
  a : Site
  b : Site
  c : Site
  deriving DecidableEq

def index (v : Site) : Vertex:=Fin.ofNat 12 (v.val-32)
def isSite (u : Site) := decide (32≤u.val ∧ u.val<44)
def trueFace (X : Finset DiskCovering.N28.Lower.B16.LowDegree.WideCore.Face) (a b c : Site) :=
  isSite a && isSite b && isSite c && decide ({index a,index b,index c}∈X)

def trace (f : Payment.Triple) : List Arc:=[⟨f.a,f.b,1⟩,⟨f.b,f.c,1⟩,⟨f.c,f.a,1⟩]

/-- This search only proposes a triangulation. Its entirely signed perimeter,
three true labels of every face, and total price are checked separately. -/
def fill (X : Finset DiskCovering.N28.Lower.B16.LowDegree.WideCore.Face) : Nat→Site→List Site→Site→Option (List Payment.Triple)
  | _,_,[],_ => some []
  | 0,_,_::_,_ => none
  | n+1,a,l@(_::_),b =>
    (List.range l.length).findSome? fun j=>do
      let t←l[j]?
      if !trueFace X a t b then none else
        let left←fill X n a (l.take j) t
        let right←fill X n t (l.drop (j+1)) b
        return ⟨a,t,b⟩::left++right

def filling (X : Finset DiskCovering.N28.Lower.B16.LowDegree.WideCore.Face) (arcs : List Arc) : Option (List Payment.Triple) := do
  let nodes:=arcs.map DiskCovering.N28.Lower.Energy.Area.Network.Arc.i
  let a←nodes.head?
  let b←nodes.getLast?
  fill X nodes.length a (nodes.tail.take (nodes.length-2)) b

def paidCut (X : Finset DiskCovering.N28.Lower.B16.LowDegree.WideCore.Face) (arcs : List Arc) (cap : ℚ) :=
  (filling X arcs).any fun tris=>
    decide ((tris.length:ℚ)*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap≤cap) &&
    tris.all (fun f=>trueFace X f.a f.b f.c) && DiskCovering.N28.Lower.B16.LowDegree.PortBalance.agrees arcs (tris.flatMap trace)

def extra (X : Finset DiskCovering.N28.Lower.B16.LowDegree.WideCore.Face) : Charge→Bool
  | .face a b c _ _ _ _ => trueFace X a b c
  | .upperNorm j _ cap => decide (j.val=43 ∧ cap=(5-1/U)^2)
  | .upperArea arcs _ cap => paidCut X arcs cap
  | _ => false

noncomputable section
open scoped Classical BigOperators
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
section
variable (T : Chart A 12) (rev : Bool)
private theorem real_face (hn : NormalizedCover d upperRadius) {a b c : Site}
    (valid : trueFace T.patch a b c=true) :
    ∃ p : Point,sqDist p (reflected rev (d (T.node (index a))))=
      sqDist p (reflected rev (d (T.node (index b)))) ∧
      sqDist p (reflected rev (d (T.node (index a))))=
      sqDist p (reflected rev (d (T.node (index c)))) ∧
      sqDist p (reflected rev (d (T.node (index a))))≤upperRadius^2 := by
  let mem : DiskCovering.N28.Lower.B16.LowDegree.WideCore.Face:={index a,index b,index c}
  have hm : mem∈T.patch:=of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
  have hf:=(Finset.mem_filter.mp hm).2
  let f : VoronoiFace d:=⟨T.push mem,(Finset.mem_filter.mp hf).1⟩
  exact witness hn f (by simp [f,DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart.push,mem]) rev

theorem triangle {Y : Site→Point} (hn : NormalizedCover d upperRadius)
    (hY : ∀ i,isSite i=true → Y i=reflected rev (d (T.node (index i))))
    {a b c : Site} (valid : trueFace T.patch a b c=true) :
    ∃ p:Point, sqDist p (Y a)=sqDist p (Y b) ∧ sqDist p (Y a)=sqDist p (Y c) ∧ sqDist p (Y a)≤upperRadius^2 := by
  have h:=Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1
  have ab:=Bool.and_eq_true_iff.mp h.1
  rw [hY _ ab.1,hY _ ab.2,hY _ h.2]
  exact real_face T rev hn valid

theorem cut_from {Y : Site→Point} (hn : NormalizedCover d upperRadius)
    (hY : ∀ i,isSite i=true → Y i=reflected rev (d (T.node (index i))))
    {arcs : List Arc} {cap : ℚ} (fs : List Payment.Triple)
    (budget : decide ((fs.length:ℚ)*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap≤cap)=true)
    (real : fs.all (fun f=>trueFace T.patch f.a f.b f.c)=true)
    (balanced : DiskCovering.N28.Lower.B16.LowDegree.PortBalance.agrees arcs (fs.flatMap trace)=true) :
    DiskCovering.N28.Lower.Energy.Area.Network.area arcs Y≤(cap:ℝ)*upperRadius^2 := by
  have bound (t : Payment.Triple) (h : trueFace T.patch t.a t.b t.c=true) :
      DiskCovering.N28.Lower.Energy.Area.Network.area (trace t) Y≤(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 := by
    obtain ⟨p,ab,ac,ha⟩:=triangle T rev hn hY h
    have hh:=DiskCovering.N28.Lower.Classification.FaceBudget.triangle_bound ha (ab ▸ ha) (ac ▸ ha)
    have cone : 3*Real.sqrt 3/4*upperRadius^2 ≤ (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 :=
      mul_le_mul_of_nonneg_right ElevenShell.StarExclusion.sharp_le_triangleCap (sq_nonneg upperRadius)
    simp only [DiskCovering.N28.Lower.Energy.Area.Network.area,trace,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.cast_one,one_mul,add_zero]
    linarith only [hh,cone]
  have total (l : List Payment.Triple) (hl : ∀ t∈l,trueFace T.patch t.a t.b t.c=true) :
      DiskCovering.N28.Lower.Energy.Area.Network.area (l.flatMap trace) Y≤l.length*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 := by
    induction l with
    | nil => simp [DiskCovering.N28.Lower.Energy.Area.Network.area]
    | cons a l ih =>
      have rem:=ih (fun t ht=>hl _ (List.mem_cons_of_mem _ ht))
      have one:=bound a (hl _ List.mem_cons_self)
      simp only [List.flatMap_cons,DiskCovering.N28.Lower.B16.LowDegree.PortBalance.area_append,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
  rw [DiskCovering.N28.Lower.B16.LowDegree.PortBalance.sound _ _ balanced Y]
  exact (total fs (List.all_eq_true.mp real)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast of_decide_eq_true budget) (sq_nonneg upperRadius))
theorem cut {Y : Site→Point} (hn : NormalizedCover d upperRadius)
    (hY : ∀ i,isSite i=true → Y i=reflected rev (d (T.node (index i))))
    {arcs : List Arc} {cap : ℚ} (v : paidCut T.patch arcs cap=true) :
    DiskCovering.N28.Lower.Energy.Area.Network.area arcs Y≤(cap:ℝ)*upperRadius^2 := by
  obtain ⟨fs,_,ok⟩:=(Option.any_eq_true _ _).mp v
  obtain ⟨left,balanced⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨budget,real⟩:=Bool.and_eq_true_iff.mp left
  exact cut_from T rev hn hY fs budget real balanced

end

variable {rev : Bool} (S : Reading 11 A.rim.size rev) {z : Fin 28} (D : deepSites d={z})
theorem physical (h16 : C.count=16) (h11 : A.rim.size=11) (hu : σ≤upperRadius) (hn : NormalizedCover d upperRadius)
    {Y : Site→Point} (hY : ∀ i,isSite i=true → Y i=reflected rev (d ((DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).node (index i))))
    (q : Charge) (v : extra (DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).patch q=true) : q.Physical Y := by
  cases q <;> try contradiction
  case face a b c x y t pay => exact triangle (DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D) rev hn hY v
  case upperArea arcs w cap => exact cut (DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D) rev hn hY v
  case upperNorm j w cap =>
    obtain ⟨pos,rfl⟩:=of_decide_eq_true v
    have read:=hY j (by apply decide_eq_true; omega)
    have last : (DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).node (index j)=z := by simp [DiskCovering.N28.Lower.Classification.OneDeepPatch.chart,index,pos]
    rw [last] at read
    obtain ⟨_,a,ha,bd⟩:=DiskCovering.N28.Lower.B16.LowDegree.RimBudget.eleven_le A h16 hu h11
    have eq : z=a:=by simpa only [ha,Finset.mem_singleton] using (show z∈deepSites d by simp [D])
    subst a
    change sqNorm (Y j)≤_
    rw [read]
    have norm : sqNorm (reflected rev (d z))=sqNorm (d z):=by cases rev <;> simp [reflected,Geometry.Basic.OrthogonalPhase.reflect_norm]
    rw [norm]
    have scalar : (((5-1/U)^2:ℚ):ℝ)*(U:ℝ)^2=(5*upperRadius-1)^2:=by norm_num [U,DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal,upperRadius,upperRadiusQ]
    rwa [scalar]

theorem excludes (h16 : C.count=16) (h11 : A.rim.size=11) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    {x : Fin 28} (hx : x∉unitBoundaryCells d) (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5)
    (slots : coversSlots (DiskCovering.N28.Lower.Classification.AnnularReading.word A S)=true) (b : Σ keys,Block keys)
    (r : Row) (hr : r∈b.2.rows)
    (accepted : r.charges.all (fun q=>allowed (DiskCovering.N28.Lower.Classification.AnnularReading.word A S) q || extra (DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).patch q)=true) : False := by
  obtain ⟨O,H⟩:=DiskCovering.N28.Lower.Classification.AnnularReading.actual_faces A S h16 (by decide) Q ho
  let w:=DiskCovering.N28.Lower.Classification.AnnularReading.word A S
  let tail:=fun _ : Site=>reflected rev (d z)
  let L:=layoutWith S O H h16 (by decide) tail
  have len : w.length=11:=DiskCovering.N28.Lower.Classification.AnnularReading.word_length A S
  have read (j : Site) (hj : isSite j=true) : L.point j=reflected rev (d ((DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).node (index j))) := by
    obtain ⟨lo,hi⟩:=of_decide_eq_true hj
    by_cases boundary : j.val<43
    · let i : Fin 11:=⟨j.val-32,by omega⟩
      let t : Fin w.length:=Fin.cast len.symm i
      have eq:=L.shellSite t
      have id : siteAt (32+i.val)=j:=by apply Fin.ext; simp only [siteAt,i,Fin.val_ofNat,Nat.add_sub_of_le lo,Nat.mod_eq_of_lt j.isLt]
      change L.point (siteAt (32+i.val))=reflected rev (d (A.rim.vertex (((UnmarkedRing.Reading.castSource len S)).map t))) at eq
      rw [cast_map,id] at eq
      simpa [DiskCovering.N28.Lower.Classification.OneDeepPatch.chart,index,Fin.ofNat,Nat.mod_eq_of_lt (show j.val-32<12 by omega),i,show j.val-32<11 by omega,t] using (show _ = reflected rev (d (DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S i)) from eq)
    · have last : j.val=43:=by omega
      simp [L,UnmarkedRing.Layout.point,layoutWith,last,tail,DiskCovering.N28.Lower.Classification.OneDeepPatch.chart,index,Fin.ofNat]
  apply DiskCovering.N28.Lower.Energy.Area.Network.excludes r (b.2.checked_rows r hr) L.point
  intro q hq
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp accepted q hq) with ordinary|central
  · exact physical_points_with S O H tail h16 (by decide) ho hn hu hx hd slots q ordinary
  · exact physical S D h16 h11 hu hn read q central

end
end DiskCovering.N28.Lower.B16.LowDegree.WideCore.Payment
