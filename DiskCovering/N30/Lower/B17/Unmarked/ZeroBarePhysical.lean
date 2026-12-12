module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroBarePhysical
open Model.ZeroBareRows DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows Leaves.K9.LeafNineMount Leaves.K9.LeafNineTariff Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
open Energy.Schur.Exact.HermitianSchur DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Classical BigOperators

private theorem ids : ∀i:Fin 17,own i.val=17+i.val ∧ own (i.val+1)=17+(i+1).val:=by decide
variable {k : ℕ} [NeZero k]
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=k) (hb : M.diagram.B=17) (p : Motion k) {fs : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cells} {inside : Fin 13→Fin M.diagram.m}
variable (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p fs inside) {F : List Triangle} {ws : List Nat}
variable (fit : DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.Fits k ws F fs) (net : Mesh M P hk hb p (code (u k ws))) (small : k≤13)
local notation "D" => M.diagram
local notation "C" => DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small

def leg (z : Fin 88→Point) (j : Nat) := sqDist (z (node j)) (z (node (own j)))
def refl (z : Fin 88→Point) (k : Nat) (ws : List Nat) (j : Nat) :=
  let t:=(ownerRows k (u k ws)).getD j (0,0,0)
  sqDist (z (node t.1)) (B16.Individual.ReflectedSlack.other
    (z (node (own j))) (z (node (own (j+1)))) (z (node j)))

structure SwitchData (z : Fin 88→Point) (k : Nat) (ws : List Nat) (r : ℝ) (j : Nat) : Prop where
  soft : let t:=(ownerRows k (u k ws)).getD j (0,0,0)
    eval z (Leaves.K9.LeafNinePatterns.softBlock j t.1 (own j) (own (j+1))).1≤(28/5:ℝ)*(U:ℝ)^2
  equal : leg z j=sqDist (z (node j)) (z (node (own (j+1))))
  upper : leg z j≤(U:ℝ)^2
  geometry : B16.Individual.ReflectedSlack.Shape r (leg z j) (refl z k ws j)
  slack : r*(refl z k ws j-r^2)≤r^2-leg z j

local notation "z" => point D hb C

theorem switchData (i : Fin 17) : SwitchData z k ws M.diagram.rho i.val:=by
  let t:=(ownerRows k (u k ws)).getD i.val (0,0,0)
  obtain ⟨hit,lo,up,sides⟩:=fit.2.2.2 i
  change t∈_ at hit
  change 34≤t.1 at lo
  change t.1<34+k at up
  change t.2=(own i.val,own (i.val+1)) at sides
  obtain ⟨f,verts⟩:=(DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.original M P hk hb p N fit net small
    (show t∈(source k ws F).faces from List.mem_append_left _ (List.mem_append_right _ hit))).2
  let v:=((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).site) t.1
  let A:=M.diagram.boundary.owner (ownerIndex D hb ((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).start) ((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).back) i)
  let B:=M.diagram.boundary.owner (ownerIndex D hb ((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).start) ((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).back) (i+1))
  let q:=Leaves.K9.LeafNineMount.pinIndex D hb ((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).start) ((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).back) i
  have isV:v∈originalBlock M.root:=by
    change (if t.1<34 then _ else _)∈_
    rw [ite_eq_right (Nat.not_lt.mpr lo)]
    exact N.interior _
  have distinct (s : Fin M.diagram.B) : v≠M.diagram.boundary.owner s:=fun h=>
    DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (originalBlock_subset M.root isV) (h.symm ▸ M.diagram.boundary.owner_boundary s)
  have sites : f.val={v,A,B}:=by
    rw [verts]
    change (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.names t).image ((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).site)=_
    obtain ⟨v0,a,b⟩:=t
    simp only [Prod.mk.injEq] at sides
    simp only [DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.names,Finset.image_insert,Finset.image_singleton,sides.1,sides.2,(ids i).1,(ids i).2,((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).owner)]
    rfl
  have equal : sqDist (M.diagram.boundary.switch q) (M.diagram.center A)=sqDist (M.diagram.boundary.switch q) (M.diagram.center B):=by
    rcases endpoints D hb ((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).start) i ((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).back) with ⟨a,b⟩|⟨b,a⟩
    · simpa only [A,B,q,a,b] using M.diagram.boundary.switch_equidistant q
    · simpa only [A,B,q,a,b] using (M.diagram.boundary.switch_equidistant q).symm
  have original : ( sqDist (M.diagram.center v) (B16.Individual.ReflectedSlack.other (M.diagram.center A) (M.diagram.center B) (M.diagram.boundary.switch q))+
      23/10*(sqDist (M.diagram.boundary.switch q) (M.diagram.center A)+sqDist (M.diagram.boundary.switch q) (M.diagram.center B))≤28/5*(U:ℝ)^2) ∧
      B16.Individual.ReflectedSlack.Shape M.diagram.rho (sqDist (M.diagram.boundary.switch q) (M.diagram.center A))
      (sqDist (M.diagram.center v) (B16.Individual.ReflectedSlack.other (M.diagram.center A) (M.diagram.center B) (M.diagram.boundary.switch q))) ∧
      M.diagram.rho*(sqDist (M.diagram.center v) (B16.Individual.ReflectedSlack.other (M.diagram.center A) (M.diagram.center B) (M.diagram.boundary.switch q))-M.diagram.rho^2)≤
        M.diagram.rho^2-sqDist (M.diagram.boundary.switch q) (M.diagram.center A):=by
    have a:A∈f.val:=by rw [sites];simp
    have b:B∈f.val:=by rw [sites];simp
    have c:v∈f.val:=by rw [sites];simp
    have sw (x y w : Point) : B16.Individual.ReflectedSlack.other x y w=B16.Individual.ReflectedSlack.other y x w:=by
      ext <;> dsimp [B16.Individual.ReflectedSlack.other] <;> ring
    have rp:=Classification.OwnerAreaBudget.positive_radius D
    have r3:3*M.diagram.rho≤1:=by have hr:=Leaves.K9.LeafNineArea.original_radius M;norm_num [U] at hr;linarith only [hr]
    rcases endpoints D hb ((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).start) i ((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).back) with ⟨a0,b0⟩|⟨b0,a0⟩
    · simp only [A,B,a0,b0] at a b ⊢
      exact ⟨Leaves.K9.LeafNineSoft.physical D (Leaves.K9.LeafNineArea.original_radius M) q f a b c (distinct _) (distinct _),
        B16.Individual.ReflectedSlack.physical_shape D rp r3 q f a b c (distinct _) (distinct _),
        B16.Individual.ReflectedSlack.physical D rp r3 q f a b c (distinct _) (distinct _)⟩
    · simp only [A,B,a0,b0] at a b ⊢
      rw [sw]
      refine ⟨?_,?_⟩
      · rw [add_comm (sqDist _ _) (sqDist _ _)]
        exact Leaves.K9.LeafNineSoft.physical D (Leaves.K9.LeafNineArea.original_radius M) q f b a c (distinct _) (distinct _)
      · rw [←M.diagram.boundary.switch_equidistant q]
        exact ⟨B16.Individual.ReflectedSlack.physical_shape D rp r3 q f b a c (distinct _) (distinct _),
          B16.Individual.ReflectedSlack.physical D rp r3 q f b a c (distinct _) (distinct _)⟩
  have range:t.1<47:=by omega
  have ox (a : Fin 17) : z (node (17+a.val))=Leaves.K9.LeafNineMount.mirror ((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).back) (M.diagram.center (M.diagram.boundary.owner (ownerIndex D hb ((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).start) ((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).back) a))):=by
    rw [site D hb C _ (by omega) (by change 17+a.val<47;omega),((DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net small).owner)]
  constructor
  · change eval z (Leaves.K9.LeafNinePatterns.softBlock i.val t.1 (own i.val) (own (i.val+1))).1≤_
    rw [Leaves.K9.LeafNineSoft.value,(ids i).1,(ids i).2,ox i,ox (i+1),pin D hb C i,
      site D hb C _ (by omega) range,Leaves.K9.LeafNineSoft.reflected,dist_mirror,dist_mirror]
    exact original.1
  · dsimp only [leg]
    rw [(ids i).1,(ids i).2,ox i,ox (i+1),pin D hb C i,dist_mirror,dist_mirror]
    exact equal
  · exact rods D hb C (Leaves.K9.LeafNineArea.original_radius M) (e:=(i.val,own i.val)) (by
      apply List.mem_append_left
      apply List.mem_flatMap.mpr
      exact ⟨i.val,List.mem_range.mpr i.isLt,by simp [own,Nat.mod_eq_of_lt i.isLt]⟩)
  · dsimp only [leg,refl]
    change B16.Individual.ReflectedSlack.Shape M.diagram.rho _ (sqDist (z (node t.1)) _)
    rw [(ids i).1,(ids i).2,ox i,ox (i+1),pin D hb C i,site D hb C _ (by omega) range,
      Leaves.K9.LeafNineSoft.reflected,dist_mirror]
    exact original.2.1
  · dsimp only [leg,refl]
    change M.diagram.rho*(sqDist (z (node t.1)) _-M.diagram.rho^2)≤_
    rw [(ids i).1,(ids i).2,ox i,ox (i+1),pin D hb C i,site D hb C _ (by omega) range,
      Leaves.K9.LeafNineSoft.reflected,dist_mirror]
    exact original.2.2

theorem switch (role : Role) (i : Fin 17) : Classification.UnifiedKernels.HermitianBudget.Realizes U z (mixedRow k ws role i.val):=by
  have h:=switchData M P hk hb p N fit net small i
  exact soft_bound k ws role i.val h.soft h.equal h.upper

theorem shellArea (sz : k=10 ∨ k=11) :
    eval z (shellPolygon k)=B16.Individual.RimFlux.flux D P/2:=by
  let ext:=DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chart M P hk hb p net fit.1 (by intro t h;simp [u] at h)
  let y:=point D hb ext
  have coz (s : Fin k) : z (node (34+s.val))=y (node (34+s.val)):=by
    have lb : 17≤34+s.val:=by omega
    have ub:34+s.val<34+k:=by omega
    dsimp only [y]
    rw [site D hb C _ lb (by change 34+s.val<47;omega),site D hb ext _ lb ub]
    change Leaves.K9.LeafNineMount.mirror p.back (M.diagram.center (DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.addr M P hk hb p (inside:=inside) (34+s.val)))=_
    rw [DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.addr_small M P hk hb p N _ ub];rfl
  have shell : eval z (shellPolygon k)=eval y (shellPolygon k):=by
    have order : let w:=(List.range k).map (shell k)
        w.zip (w.tail++w.take 1)=(List.finRange k).map (fun i=>(34+i.val,34+(i+1).val)):=by
      rcases sz with rfl|rfl <;> (have hi : ‹NeZero _› = Nat.instNeZeroSucc := Subsingleton.elim _ _; rw [hi]; decide)
    rw [shellPolygon,cycle,Leaves.K9.LeafNineMount.eval_line,Leaves.K9.LeafNineMount.eval_line,order,List.map_map,List.map_map,←List.ofFn_eq_map,←List.ofFn_eq_map,List.sum_ofFn,List.sum_ofFn]
    simp only [Function.comp_apply,coz]
  rw [shell,Model.ZeroCapPhysical.frameArea M P hk hb p net fit.1 (by intro t h;simp [u] at h) sz]

include N fit net small in
theorem excluded (sz : k=10 ∨ k=11) (hm : M.diagram.m=30) (whole : originalBlock M.root=Q D)
    (S : Classification.OriginalShape.Shape M P) (no : ears D=0) (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (atlas : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.TrueAtlas k fs) (role : Role) (d : Anchor)
    (accepted : accept k ws F (DiskCovering.N30.Lower.B17.BareCollar.debit (DiskCovering.N30.Lower.B17.BareCollar.bare (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.find k fs)).val)
      (DiskCovering.N30.Lower.B17.BareCollar.joint (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.find k fs)) role d=true) : False:=by
  have start:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.pay M P hk p N atlas small
  let cut:= (∅:Finset M.diagram.Face)
  have tax:=DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas.physical M P hm hb whole S low cut (by simp [cut]) (by simp [cut]) _ _ start.1 start.2
  let ext:=DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chart M P hk hb p net fit.1 (by intro t h;simp [u] at h)
  let y:=point D hb ext
  have unpin (i : Fin 17) : z (node i.val)=y (node i.val):=by dsimp only [y];rw [pin D hb C i,pin D hb ext i];rfl
  have target : eval z DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective=eval y DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective:=by
    have order : pinEdges=(List.finRange 17).map (fun i=>(node i.val,node (i+1).val)):=by decide
    rw [DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective,Classification.UnifiedKernels.OriginalTerms.eval_polygon,Classification.UnifiedKernels.OriginalTerms.eval_polygon,order,List.map_map,List.map_map,←List.ofFn_eq_map,←List.ofFn_eq_map,List.sum_ofFn,List.sum_ofFn]
    simp only [Function.comp_apply,unpin]
  apply sound k ws F _ _ role d accepted z (fun _ hit=>rods D hb C (Leaves.K9.LeafNineArea.original_radius M) hit) (pin_unit D hb C)
  · rw [show ownerPolygon=cycle 1 ((List.range 17).map (17+·)) by unfold ownerPolygon;congr 1,Leaves.K9.LeafNinePay.owner D hb C]
    push_cast;exact tax.owner
  · have hsh:=tax.shell;rw [hk] at hsh
    rw [shellArea M P hk hb p N fit net small sz]
    push_cast;exact hsh
  · intro j hj;exact switch M P hk hb p N fit net small role (⟨j,hj⟩:Fin 17)
  · rw [target];exact Model.ZeroCapPhysical.price_floor M P hk hb p net fit.1 (by intro t h;simp [u] at h) hm no

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroBarePhysical
