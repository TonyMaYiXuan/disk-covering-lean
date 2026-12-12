module

public import DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusChart
public import DiskCovering.N30.Lower.Classification.OwnerRealizations

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus.Chart
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross dot length sqNorm)
open DiskCovering.N30.Lower.B17.FourDeep (anchorFloor)
open DiskCovering.N30.Lower.Classification Classification.OwnerRealizations Classification.ShortCaps Classification.ShortSeparator
open Classification.EighteenFan.OuterPairs B15.PositiveCells.ShellFan DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators Classical

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=M.diagram.interiorSites)

private theorem tile_count (size : P.size=9) (i k : ℕ) (hk : k<(raw M P full (pos9 i)).length) :
    (tiles (raw M P full) i k).length=(raw M P full (pos9 i)).getD k 0:=by
  let s:=shellAt M P i
  have fit : k<width M P full s:=by simpa only [raw,List.length_ofFn,wrap M P size] using hk
  have eq : (raw M P full (pos9 i)).getD k 0=jump M P full s ⟨k,fit⟩:=
    (raw_cost M P full size i k).trans (dite_eq_left fit)
  unfold tiles
  rw [eq]
  unfold jump
  split <;> simp

theorem faces_count (size : P.size=9) (R : Ring M P full) : (faces (raw M P full)).length=26:=by
  let w:=raw M P full
  have each (i : ℕ) : (outer w i).length=extent w i:=by
    rw [outer,List.length_flatMap]
    change (((List.range (w (pos9 i)).length).map (fun k=>(tiles w i k).length)).sum)=_
    rw [List.map_congr_left (g:=fun k=>(w (pos9 i)).getD k 0)
      (fun k h=>tile_count M P full size i k (List.mem_range.mp h))]
    exact range_sum (fun k=>(w (pos9 i)).getD k 0) _
  have sum : (∑i∈Finset.range 9,extent w i)=17:=by
    simp_rw [show ∀i,extent w i=B18.Planar.B18Actual.RunGeometry.steps M P full (shellAt M P i) from raw_extent M P full size]
    rw [←size,←Fin.sum_univ_eq_sum_range]
    convert R.extent using 1
    exact Finset.sum_congr rfl (fun i _=>congrArg (B18.Planar.B18Actual.RunGeometry.steps M P full)
      (Fin.ext (Nat.mod_eq_of_lt i.isLt) : shellAt M P i.val=i))
  change (faces w).length=26
  rw [faces,List.length_append,List.length_map,List.length_range,List.length_flatMap]
  change ((List.range 9).map (fun i=>(outer w i).length)).sum+9=26
  simp_rw [each]
  rw [range_sum,sum]

/-- The original 69 points form three labelled collections: seventeen switches,
twenty-six sites (owners and shells), and twenty-six exterior face witnesses.
All 112 legs use the radius of this one strict cover. -/
structure Realized (w : Word) (r : ℝ) where
  count : (faces w).length=26
  pin : Fin 17 → Point
  center : Mark → Point
  witness : Fin 26 → Point
  unit : ∀j,sqNorm (pin j)=1
  pins : ∀ j : Fin 17,sqDist (pin j) (center (owner j.val))≤r^2 ∧
    sqDist (pin j) (center (owner (j.val+1)))≤r^2
  rods : ∀ k : Fin 26,let f:=(faces w).get (k.cast count.symm)
    ∀ a∈([f.1,f.2.1,f.2.2] : List Mark),sqDist (witness k) (center a)≤r^2
  anchor : (anchorFloor:ℝ)≤(1/2)*∑j : Fin 17,cross (pin j) (pin (pos17 (j.val+1)))
  owners : (∑j : Fin 17,cross (center (owner j.val)) (center (owner (j.val+1))))<
    2*r^2*(41*faceCap-1/3)
  shells : (∑i : Fin 9,cross (center (shell i.val)) (center (shell (i.val+1))))<
    2*r^2*(15*faceCap-1/3)

  angles : ∃ g : Fin 17 → ℝ,(∑j,g j)=2*Real.pi ∧ ∀j,
    0≤g j ∧ g j≤11/25 ∧
    dot (pin j) (pin (j+1))=Real.cos (g j) ∧ cross (pin j) (pin (j+1))=Real.sin (g j)

private theorem idx_wrap (hb : M.diagram.B=17) (j : ℕ) : idx M P (pos17 j).val=idx M P j:=by
  apply Fin.ext
  simp only [idx,pos17,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb,Nat.add_mod_mod]

private theorem sum_idx (hb : M.diagram.B=17) (f : Fin M.diagram.B→ℝ) :
    (∑j : Fin 17,f (idx M P j.val))=∑i,f i:=by
  let D:=M.diagram
  let a:=B18.Planar.B18Actual.RunGeometry.origin M P
  let:=a.neZero
  have std (j : Fin 17) : idx M P j.val=(j.cast hb.symm)+a:=by
    apply Fin.ext
    rw [idx,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_add]
    change (a.val+j.val)%D.B=(j.val+a.val)%D.B
    rw [Nat.add_comm a.val]
  simp_rw [std]
  exact ((finCongr hb.symm).trans (Equiv.addRight a)).sum_comp f

private theorem sum_shell (size : P.size=9) (f : Fin P.size→ℝ) :
    (∑i : Fin 9,f (shellAt M P i.val))=∑i,f i:=by
  have eq (i : Fin 9) : shellAt M P i.val=i.cast size.symm:=by
    apply Fin.ext;exact Nat.mod_eq_of_lt (size.symm ▸ i.isLt)
  simp_rw [eq];exact (finCongr size.symm).sum_comp f

theorem realize_centers (hn : M.diagram.m≤30) (hb : M.diagram.B=17) (size : P.size=9) (R : Ring M P full) :
    ∃ T : Realized (raw M P full) M.diagram.rho,∀a,T.center a=M.diagram.center (label M P a):=by
  let D:=M.diagram
  let w:=raw M P full
  have count:=faces_count M P full size R
  let T (i : Fin 26):=(faces w).get (i.cast count.symm)
  have originalAt (i : Fin 26) : original M P (T i):=
    original_faces M P full hn hb size _ (List.get_mem _ _)
  let F (i : Fin 26):=(originalAt i).choose
  let pin (j : Fin 17):=D.boundary.switch (idx M P j.val)
  let site (a : Mark):=D.center (label M P a)
  refine ⟨⟨count,pin,site,fun k=>D.witness (F k),fun j=>D.boundary.switch_unit _,?_,?_,?_,?_,?_,?_⟩,fun _=>rfl⟩
  · intro j
    dsimp only [site,pin]
    rw [owner_label M P hb,owner_label M P hb]
    rw [show idx M P (j.val+1)=D.boundary.next (idx M P j.val) from path_step D _ _]
    exact ⟨(Incident.before (D:=D) (idx M P j.val)).bound,(Incident.after (D:=D) (idx M P j.val)).bound⟩
  · intro k _ a names
    apply D.witness_rods
    rw [(originalAt k).choose_spec]
    change a∈[(T k).1,(T k).2.1,(T k).2.2] at names
    rcases (by simpa only [List.mem_cons,List.mem_nil_iff,or_false] using names :
      a=(T k).1 ∨ a=(T k).2.1 ∨ a=(T k).2.2) with rfl|rfl|rfl <;> simp
  · have eq (j : Fin 17) : pin (pos17 (j.val+1))=D.boundary.switch (D.boundary.next (idx M P j.val)):=by
      rw [show pin (pos17 (j.val+1))=_ from congrArg D.boundary.switch (idx_wrap M P hb _),idx,path_step]
      rfl
    simp_rw [eq]
    change (anchorFloor:ℝ)≤(1/2)*∑j : Fin 17,
      (fun u=>cross (D.boundary.switch u) (D.boundary.switch (D.boundary.next u))) (idx M P j.val)
    rw [sum_idx M P hb (fun u=>cross (D.boundary.switch u) (D.boundary.switch (D.boundary.next u)))]
    exact R.anchor_area
  · dsimp only [site]
    simp_rw [owner_label M P hb]
    have step (j : ℕ) : idx M P (j+1)=D.boundary.next (idx M P j):=path_step D _ _
    simp_rw [step]
    change (∑j : Fin 17,(fun v=>cross (D.center (D.boundary.owner v))
      (D.center (D.boundary.owner (D.boundary.next v)))) (idx M P j.val))<_
    rw [sum_idx M P hb (fun v=>cross (D.center (D.boundary.owner v))
      (D.center (D.boundary.owner (D.boundary.next v))))]
    exact R.area_bounds.1
  · dsimp only [site]
    simp_rw [shell_label M P size,shell_step]
    change (∑i : Fin 9,(fun v=>cross (D.center (P.vertex v)) (D.center (P.vertex (finRotate P.size v))))
      (shellAt M P i.val))<_
    rw [sum_shell M P size (fun v=>cross (D.center (P.vertex v)) (D.center (P.vertex (finRotate P.size v))))]
    exact R.area_bounds.2
  · let gap (u : Fin D.B):=2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.boundary.next u)
    refine ⟨fun j=>gap (idx M P j.val),?_,?_⟩
    · rw [sum_idx M P hb]
      simp only [gap,←Finset.mul_sum,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary,Equiv.sum_comp,(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D),mul_one]
    · intro j
      let u:=idx M P j.val
      let v:=D.boundary.next u
      have gpos:=(Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) v
      have cap:=Classification.OwnerWindows.actual_gap D (D.rho_lt.trans radius_lt_upperRadius) v
      have cap' : 2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) v≤11/25:=by
        have q:=mul_le_mul_of_nonneg_left cap.le (show 0≤2*Real.pi by positivity)
        norm_num [Classification.OwnerWindows.maxTurn] at q
        linarith only [q,Real.pi_lt_d4]
      have next : idx M P (j+1).val=v:=by
        change idx M P (pos17 (j.val+1)).val=D.boundary.next (idx M P j.val)
        rw [idx_wrap M P hb,idx,path_step]
        rfl
      change 0≤2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) v ∧ _ ∧ dot (D.boundary.switch u) (D.boundary.switch _) = _ ∧
        cross (D.boundary.switch u) (D.boundary.switch _) = _
      refine ⟨by positivity,cap',?_,?_⟩ <;> rw [next,D.boundary.switch_eq_next_start u]
      · change dot (boundaryPoint (D.boundary.turns v.castSucc)) (boundaryPoint (D.boundary.turns v.succ)) =
          Real.cos (2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) v)
        unfold dot boundaryPoint Energy.Analytic.RadialStrictVoronoiCover.arc
        rw [mul_sub,Real.cos_sub]; ring
      · change cross (boundaryPoint (D.boundary.turns v.castSucc)) (boundaryPoint (D.boundary.turns v.succ)) =
          Real.sin (2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) v)
        unfold cross boundaryPoint Energy.Analytic.RadialStrictVoronoiCover.arc
        rw [mul_sub,Real.sin_sub]; ring

theorem realize (hn : M.diagram.m≤30) (hb : M.diagram.B=17) (size : P.size=9) (R : Ring M P full) :
    Nonempty (Realized (raw M P full) M.diagram.rho):=
  ⟨(realize_centers M P full hn hb size R).choose⟩

end
end DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus.Chart
