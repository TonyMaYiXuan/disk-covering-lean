module

public import DiskCovering.N27.Lower.B16.K8.Area.RowGeometry
public import DiskCovering.N27.Lower.Residual.Area.HermitianBlock

@[expose] public section

namespace DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight
open DiskCovering.N27.Root (upperRadius_pos upperRadius)
open Geometry.Basic (cross length sqNorm)

open Residual.Area.Hermitian Residual.Area.HermitianRows
open scoped BigOperators

noncomputable section

private theorem edge_energy (z : Fin 80 → Point) (i : Fin 16) :
    (edgeAtom i).energy z =
      -2000000000 * cross (z (site i.val)) (z (site (successor i).val)) := by
  have ends : ∀ j : Fin 16, j.val ≠ 15 → site j.val ≠ site (successor j).val := by decide
  by_cases h : i.val=15
  · have hi : i=15 := Fin.ext h
    subst i
    norm_num [edgeAtom,Residual.Area.Hermitian.Atom.energy,site,successor,own,cross]
    ring
  · simp only [edgeAtom,ite_eq_right h,Residual.Area.Hermitian.Atom.energy,ite_eq_right (ends i h)]
    norm_num

private theorem sum_units (s : System 80) (z : Fin 80 → Point)
    (unit : ∀ i : Fin 16, sqNorm (z (site i.val))=1)
    (atAnchor : ∀ a ∈ units s, a.i.val<16) :
    ((units s).map (fun a => a.energy z)).sum = (((units s).map Residual.Area.Hermitian.Atom.re).sum : ℝ) := by
  have one (a : Atom 80) (ha : a ∈ units s) : a.energy z = (a.re : ℝ) := by
    have eqv : a.i=a.j := of_decide_eq_true (List.mem_filter.mp ha).2
    let i : Fin 16 := ⟨a.i.val,atAnchor a ha⟩
    have id : site i.val=a.i := Fin.ext (Nat.mod_eq_of_lt a.i.isLt)
    rw [Residual.Area.Hermitian.Atom.energy,ite_eq_left eqv]
    rw [←id,unit i,mul_one]
  rw [List.map_congr_left one]
  norm_cast
  simp only [List.map_map,Function.comp_def]

private theorem atom_split (as : List (Atom 80)) (z : Fin 80 → Point) :
    (as.map (fun a => a.energy z)).sum =
      ((as.filter (fun a => decide (a.i=a.j))).map (fun a => a.energy z)).sum +
      ((as.filter (fun a => decide (a.i≠a.j))).map (fun a => a.energy z)).sum := by
  induction as with
  | nil => simp
  | cons a t ih =>
    by_cases he : a.i=a.j <;> simp [he,ih,add_assoc,add_left_comm]

theorem rods_exclude (rs : List Rod) (s : System 80) (valid : Valid s) (hc : CheapRods rs s) :
    RefutedRods rs := by
  intro z d hd hU hunit hrod hlower
  obtain ⟨hrods,hdiag,hcycle,hprice⟩ := hc
  let pay := fun _ : Nat => upperRadius^2
  have upper : d^2 ≤ upperRadius^2 := by nlinarith [upperRadius_pos]
  have caps (e : Incidence 80) (he : e ∈ s.lengths) : e.cost z ≤ pay e.id := by
    obtain ⟨a,ha,hn⟩ := hrods e he
    have value : e.cost z = sqDist (z a.1) (z a.2) := by
      simp [Residual.Area.Hermitian.Incidence.cost,hn,Energy.Graph.IntegerGram.linear,sqDist] ; ring
    rw [value]
    exact (hrod a ha).trans upper
  have budget := valid z pay caps
  have cyc : ((cyclic s).map (fun a => a.energy z)).sum =
      -4000000000 * area16 (fun i => z (site i.val)) := by
    rw [(hcycle.map (fun a => a.energy z)).sum_eq]
    have he : (((List.finRange 16).map edgeAtom).map (fun a => a.energy z)) =
        List.ofFn (fun i : Fin 16 => -2000000000 *
          cross (z (site i.val)) (z (site (successor i).val))) := by
      apply List.ext_getElem
      · simp
      · intro j hj hj'
        simp only [List.getElem_map,List.getElem_finRange,List.getElem_ofFn,edge_energy]
        rfl
    rw [he,List.sum_ofFn,←Finset.mul_sum,area16]
    ring
  have ext : (s.atoms.map (fun a => a.energy z)).sum =
      (((units s).map Residual.Area.Hermitian.Atom.re).sum : ℝ) +
      -4000000000 * area16 (fun i => z (site i.val)) := by
    rw [atom_split s.atoms z]
    exact congrArg₂ (·+·) (sum_units s z hunit hdiag) cyc
  have payment : (s.lengths.map (fun e => (e.weight : ℝ)*pay e.id)).sum =
      ((s.lengths.map Residual.Area.Hermitian.Incidence.weight).sum : ℝ)*upperRadius^2 := by
    induction s.lengths with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul,←ih,pay]
  have strict : ((s.lengths.map Residual.Area.Hermitian.Incidence.weight).sum : ℝ)*upperRadius^2 +
      (((units s).map Residual.Area.Hermitian.Atom.re).sum : ℝ) < (4000000000 : ℝ)*(30323/10000) := by
    unfold upperRadius
    have h := (Rat.cast_lt (K := ℝ)).mpr hprice
    push_cast at h ⊢
    simpa only [List.map_map,Function.comp_def,Rat.cast_natCast,Rat.cast_intCast] using h
  rw [ext,payment] at budget
  linarith only [budget, strict, hlower]

theorem row_excludes (p : Shape) (s : System 80) (valid : Valid s) (hc : Cheap p s) :
    Refuted p := rods_exclude p.rods s valid hc

end

abbrev eightRows (g : Block) : Block := g

abbrev binds (g : Block) (rs : List (Nat × Shape)) := bindValues (eightValues g.val) rs

def checkedShapes (g : Block) (rs : List (Nat × Shape)) (h : binds g rs=true) : ShapeBlock :=
  ⟨rs.map Prod.snd, by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hl,ha⟩ := Bool.and_eq_true_iff.mp h
    let xs := eightValues g.val
    have hl' : xs.length=rs.length := of_decide_eq_true hl
    obtain ⟨j,hj,hjr⟩ := List.mem_iff_getElem.mp hr
    have hj' : j<xs.length := hl' ▸ hj
    have hz : (xs[j],rs[j]) ∈ xs.zip rs := by
      apply List.mem_iff_getElem.mpr
      exact ⟨j,by simp [hl',hj],by simp⟩
    have ok := of_decide_eq_true (List.all_eq_true.mp ha _ hz)
    rw [hjr] at ok
    exact row_excludes _ _ (g.property _ (List.mem_filter.mp (List.getElem_mem hj')).1) ok.2⟩

def joinShapes (gs : List ShapeBlock) : ShapeBlock :=
  ⟨gs.flatMap Subtype.val,by
    intro p hp
    obtain ⟨g,_,hm⟩ := List.mem_flatMap.mp hp
    exact g.property p hm⟩

end DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight
