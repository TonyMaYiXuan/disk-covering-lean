module

public import DiskCovering.N24.Lower.B14.StressTerminal
public import DiskCovering.N24.Lower.B14.Positive.Catalogue

@[expose] public section

namespace DiskCovering.N24.Lower.B14.PositiveTerminal
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.N24.Lower.B14.PositivePacket DiskCovering.N24.Lower.B14.StressTerminal Energy.Schur.Exact.HermitianSchur DiskCovering.N24.Lower.Exact.Kernels
open DiskCovering.N24.Lower.Exact.Kernels.SignedBudget
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}
    (P : Placement D C) (site : Fin 24 ↪ Fin D.m)

private def Supports (x : ℕ) (f : D.Face) : Prop :=
  ∃ a b c : Fin 24,x=tripleCode a b c ∧ f.val={site a,site b,site c}

private def pin (x : ℕ) :=
  if h : ∃ f : D.Face,Supports site x f then D.witness (Classical.choose h) else (0,0)

private theorem supported {x : ℕ} (orig : HasOriginalFace D site x) {j : Fin 24}
    (inCode : names x j.val) : sqDist (pin site x) (D.center (site j))≤D.rho^2 := by
  obtain ⟨a,b,c,f,_,_,hk,eq⟩ := orig
  have yes : ∃ f : D.Face,Supports site x f := ⟨f,a,b,c,hk,eq⟩
  rw [pin,dite_eq_left yes]
  apply cell_distance_le D.covering
  apply D.witness_nearest
  obtain ⟨a,b,c,hk,eq⟩ := Classical.choose_spec yes
  rw [eq]
  rcases inCode with p|p|p
  · have E : j=a := Fin.ext (by rw [hk,tripleCode] at p; have:=b.isLt; have:=c.isLt; omega)
    simp [E]
  · have E : j=b := Fin.ext (by rw [hk,tripleCode] at p; have:=b.isLt; have:=c.isLt; omega)
    simp [E]
  · have E : j=c := Fin.ext (by rw [hk,tripleCode] at p; have:=b.isLt; have:=c.isLt; omega)
    simp [E]

private def coords (r : Row) (x : Fin 80) : Point :=
  if h : x.val<24 then D.center (site ⟨x.val,h⟩) else
  if h' : x.val<38 then D.boundary.switch (P.anchor ⟨x.val-24,by omega⟩) else
  pin site (r.faces.getD (x.val-38) 0)

private theorem anchor_point (r : Row) (i : Fin 14) :
    coords P site r (anchorPin i)=D.boundary.switch (P.anchor i) := by
  have hi:=i.isLt
  have lo : ¬ (anchorPin i).val < 24 := by change ¬ 24 + i.val < 24; omega
  have hi : (anchorPin i).val < 38 := by change 24 + i.val < 38; omega
  simp only [coords,dite_eq_right lo,dite_eq_left hi]
  congr 2
  apply Fin.ext
  change 24+i.val-24=i.val; omega

private theorem rods (r : Row) (ok : r.rods.all (wire r)=true)
    (owner : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i))
    (faces : ∀ x∈r.faces,HasOriginalFace D site x) (t : PositiveRod 80) (tm : t∈r.rods) :
    sqDist (coords P site r t.w) (coords P site r t.i)≤D.rho^2 := by
  have row := List.all_eq_true.mp ok t tm
  simp only [wire,Bool.and_eq_true,decide_eq_true_eq] at row
  obtain ⟨⟨si,lo⟩,W⟩ := row
  let j : Fin 24 := ⟨t.i.val,si⟩
  have center : coords P site r t.i=D.center (site j) := by rw [coords,dite_eq_left si]
  rw [center]
  by_cases aw : t.w.val<38
  · let i : Fin 14 := ⟨t.w.val-24,by omega⟩
    have wi : t.w=anchorPin i := Fin.ext (by change t.w.val=24+(t.w.val-24); omega)
    rw [wi,anchor_point]
    have ends := P.anchor_ends i
    have cell := D.boundary.switch_cells (P.anchor i)
    simp only [aw,ite_true,decide_eq_true_eq] at W
    have h : site j=D.boundary.owner (P.anchor i) ∨ site j=D.boundary.owner (D.boundary.next (P.anchor i)) := by
      rcases W with u|u
      · have e : j=ownerId i := Fin.ext u
        rw [e,owner]
        rcases ends with pair|pair
        · exact Or.inl (congrArg D.boundary.owner pair.1)
        · exact Or.inr (congrArg D.boundary.owner pair.2)
      · have e : j=ownerId (finRotate 14 i) := Fin.ext (by
          change t.i.val=(finRotate 14 i).val
          rwa [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val])
        rw [e,owner]
        rcases ends with pair|pair
        · exact Or.inr (congrArg D.boundary.owner pair.2)
        · exact Or.inl (congrArg D.boundary.owner pair.1)
    rcases h with u|u
    · rw [u]; exact cell_distance_le D.covering cell.1
    · rw [u]; exact cell_distance_le D.covering cell.2
  · simp only [aw,ite_false,decide_eq_true_eq] at W
    rw [coords,dite_eq_right (by omega),dite_eq_right aw]
    have mem : r.faces.getD (t.w.val-38) 0∈r.faces := by
      simp [List.getD,W.1]
    exact supported site (faces _ mem) W.2

private def cycle14 := List.ofFn (fun i : Fin 14=>(anchorPin i,anchorPin (finRotate 14 i)))

private theorem raw_cross {n : ℕ} {r : ℝ} (D : RadialStrictVoronoiCover n r) (i : Fin D.B) :
    cross (boundaryPoint (D.boundary.turns i.castSucc)) (D.boundary.switch i)=Real.sin (2*D.halfArc i) := by
  rw [show D.boundary.switch i=boundaryPoint (D.boundary.turns i.succ) by rfl,(Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)]
  unfold Energy.Analytic.RadialStrictVoronoiCover.arc boundaryPoint cross
  rw [show 2*(Real.pi*(D.boundary.turns i.succ-D.boundary.turns i.castSucc))=
    2*Real.pi*D.boundary.turns i.succ-2*Real.pi*D.boundary.turns i.castSucc by ring,Real.sin_sub]
  ring

private theorem translates (z : Fin 80→Point) (p : Point) :
    (cycle14.map (fun e=>cross (shifted (z e.1) p) (shifted (z e.2) p))).sum=
    (cycle14.map (fun e=>cross (z e.1) (z e.2))).sum := by
  simp only [cycle14,List.map_ofFn,List.sum_ofFn,Function.comp_apply,shifted_cross,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have eq := Equiv.sum_comp (finRotate 14) (fun i : Fin 14=>cross p (z (anchorPin i)))
  linarith

/-- A positive Schur row refutes a genuine full set of original face
names, for arbitrary cyclic starting labels and also reflected labels.
The same receiver applies when one interior vertex is the unique leaf. -/
theorem impossible (r : Row) (ok : DiskCovering.N24.Lower.B14.PositivePacket.check r=true)
    (owner : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i))
    (faces : ∀ x∈r.faces,HasOriginalFace D site x) (hr : D.rho≤comparisonRadius) : False := by
  obtain ⟨pos,wireOK⟩ := Bool.and_eq_true_iff.mp ok
  simp only [DiskCovering.N24.Lower.B14.PositiveStress.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pos
  obtain ⟨⟨pr,cost⟩,schur⟩ := pos
  let z := coords P site r
  let v (j : Fin 80) := view P.rev (z j)
  have hu : D.rho^2≤comparisonRadius^2 := sq_le_sq' (by linarith [D.radius_nonneg]) hr
  have pay := rods_at_most v r.stress.pin r.rods (comparisonRadius^2) (by
    intro t tm
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast pr t tm)
    change sqDist (view P.rev (z t.w)) (view P.rev (z t.i))≤_
    rw [view_dist]; exact (rods P site r wireOK owner faces t tm).trans hu)
  have psd := Energy.Schur.Exact.HermitianSchur.check_sound r.stress.terms schur (fun i=>shifted (v i) (v r.stress.pin))
  have cyc := P.anchor_cycle z (anchor_point P site r)
  have poly : r.stress.polygon=cycle14 := anchorWheel
  have area := cross_cycle cyc
  simp_rw [raw_cross] at area
  rw [DiskCovering.N24.Lower.B14.PositiveStress.terms,eval_append,cross_total,poly,translates] at psd
  have scale := mul_lt_mul_of_pos_right (show (r.stress.cost:ℝ)<(areaRatio:ℝ) by exact_mod_cast cost)
    (by norm_num [comparisonRadius,comparisonQ] : 0<comparisonRadius^2)
  have physical := switch_area_lower D hr
  change eval (fun i => shifted (v i) (v r.stress.pin))
    (r.stress.rods.map (fun e => (e.price,e.atom r.stress.pin))) ≤
    (r.stress.cost:ℝ)*comparisonRadius^2 at pay
  change (cycle14.map (fun t=>cross (v t.1) (v t.2))).sum=_ at area
  rw [area] at psd
  linarith only [psd,pay,scale,physical]

theorem at_index (i : Fin DiskCovering.N24.Lower.B14.Positive.checkedRows.val.size)
    (owner : ∀ j : Fin 14,site (ownerId j)=D.boundary.owner (P.O j))
    (faces : ∀ x∈(DiskCovering.N24.Lower.B14.Positive.checkedRows.val.get i).faces,HasOriginalFace D site x)
    (hr : D.rho≤comparisonRadius) : False :=
  impossible P site _ (DiskCovering.N24.Lower.B14.Positive.checkedRows.property i) owner faces hr

def Absent (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) : Prop :=
  ∀ (P : Placement D C) (site : Fin 24 ↪ Fin D.m),
    (∀ j : Fin 14,site (ownerId j)=D.boundary.owner (P.O j)) →
    ∀ i : Fin DiskCovering.N24.Lower.B14.Positive.checkedRows.val.size,¬∀ x∈(DiskCovering.N24.Lower.B14.Positive.checkedRows.val.get i).faces,HasOriginalFace D site x

theorem absent (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (hr : D.rho≤comparisonRadius) :
    Absent D C := fun P site own i faces=>at_index P site i own faces hr

end
end DiskCovering.N24.Lower.B14.PositiveTerminal
