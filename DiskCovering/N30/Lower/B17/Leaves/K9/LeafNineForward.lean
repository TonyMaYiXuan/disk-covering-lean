module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNumbering
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNumbering
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineForward
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNumbering
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
theorem digit_mem (w : List ℕ) (small : ∀d∈w,d≤4) : w∈digits w.length w.sum:=by
  induction w with
  | nil=>decide
  | cons d tail ih=>
    have here:=small d (by simp)
    have tailMem:=ih (fun a h=>small a (by simp [h]))
    apply List.mem_flatMap.mpr
    refine ⟨d,List.mem_range.mpr ?_,List.mem_map.mpr ⟨tail,?_,rfl⟩⟩
    · simp only [List.sum_cons];omega
    · simpa only [List.sum_cons,Nat.add_sub_cancel_left] using tailMem

def bounds (s : Source) : Bool:=decide (34≤s.witnessStart ∧ s.witnessStart+s.faces.length≤88) &&
  s.faces.all (fun t=>[t.1,t.2.1,t.2.2].all (fun v=>decide (17≤v ∧ v<s.witnessStart)))

set_option maxRecDepth 4096 in
private theorem extent : ∀k : Fin 4,(words 9 k).all (fun w=>bounds (ringSource 9 k w))=true:=by native_decide

theorem extent_at (k : Fin 4) (w : Word) (hit : w∈words 9 k) : bounds (ringSource 9 k w)=true:=
  List.all_eq_true.mp (extent k) w hit

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} (V : Roles M.diagram (p:=p) (x:=x)) (i : Fin P.size) (B : Band M P V 8 i) (hb : M.diagram.B=17)
local notation "W" => word M P V i B

include hb in
theorem alignment (j : Fin 17) :
    name M P V i (17+j.val)=M.diagram.boundary.owner (ownerIndex D hb (V.a.cast hb) false j):=by
  have label:=owner_name M P V i hb j.val
  rw [show own j.val=17+j.val by simp [own,Nat.mod_eq_of_lt j.isLt]] at label
  rw [label];apply congrArg M.diagram.boundary.owner;apply Fin.ext
  simp only [DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePorts.pin,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,
    ownerIndex,Bool.false_eq_true,ite_false,Fin.val_cast,Fin.val_add,hb]

/-- A forward-priced original annulus obtains its original witnesses solely from the
triangle list and its true band. No assignment of physical faces is an input. -/
theorem chart (k : Fin 4) (kind : role k=[V.l,V.q,V.r])
    (marked : (if k.val=3 then 1 else 0)=B.leafMask) (hit : W∈words 9 k) :
    ∃C : Chart D hb (ringSource 9 k W), C.back=false ∧ C.site=name M P V i := by
  let s:=ringSource 9 k W
  let ns:=name M P V i
  have forms : ∀t∈s.faces,simplex M P V i t:=all_faces M P V i hb B k kind marked
  let faceAt (j : ℕ) := if h : j<s.faces.length then
    (Classical.choice (forms (s.faces.get ⟨j,h⟩) (s.faces.get_mem _))).face else P.outsideFace i
  have fits:=Bool.and_eq_true_iff.mp (extent_at k W hit)
  obtain ⟨first,last⟩:=of_decide_eq_true fits.1
  refine ⟨⟨V.a.cast hb,false,first,last,ns,alignment M P V i hb,faceAt,?_⟩,rfl,rfl⟩
  intro t j atJ v vert
  have lim:=(List.mem_zipIdx' atJ).1
  have eq:=List.mk_mem_zipIdx_iff_getElem?.mp atJ
  rw [List.getElem?_eq_getElem lim] at eq
  have tj : s.faces.get ⟨j,lim⟩=t:=Option.some.inj eq
  have inS : t∈s.faces:=tj ▸ s.faces.get_mem _
  have b:=of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp fits.2 t inS) v vert)
  refine ⟨b.1,b.2,?_⟩
  subst t
  have fl:=(Classical.choice (forms (s.faces.get ⟨j,lim⟩) (s.faces.get_mem _))).labels
  change ns v∈(faceAt j).val
  have fixed : (faceAt j).val={ns (s.faces.get ⟨j,lim⟩).1,ns (s.faces.get ⟨j,lim⟩).2.1,ns (s.faces.get ⟨j,lim⟩).2.2}:=by
    dsimp only [faceAt,ns]; rw [dite_eq_left lim]; exact fl
  rw [fixed]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at vert
  rcases vert with rfl|rfl|rfl <;> simp

theorem words_of (k : Fin 4) (kind : role k=[V.l,V.q,V.r])
    (ears : ((word M P V i B).ears)∈masks k ((word M P V i B).body))
    (side : k.val≠0 ∧ k.val≠2 ∨ ordinal W≤ordinal (reflected W)) : W∈words 9 k:=by
  have small : ∀d∈((word M P V i B).body),d≤4:=by
    intro d hd
    obtain ⟨j,eq⟩:=List.mem_ofFn.mp hd
    exact eq ▸ B.widths j
  have root:=B.total
  have wt : (17-(role k).sum)=((word M P V i B).body.sum):=by
    rw [kind];change 17-(V.l+(V.q+(V.r+0)))=(List.ofFn B.width).sum;omega
  have mem : ((word M P V i B).body)∈digits (9-1) (17-(role k).sum):=by
    rw [wt];simpa [word] using digit_mem ((word M P V i B).body) small
  exact List.mem_flatMap.mpr ⟨((word M P V i B).body),mem,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨((word M P V i B).ears),ears,rfl⟩,decide_eq_true side⟩⟩

include hb in
/-- All normally ordered rings in the four price families are excluded on the
original sites, switches and positive faces, including zero-length receivers. -/
theorem ring (hk : P.size=9) (S : Classification.OriginalShape.Shape M P) (three : (deepSites M.diagram.center).card=3)
    (k : Fin 4) (kind : role k=[V.l,V.q,V.r]) (marked : (if k.val=3 then 1 else 0)=B.leafMask)
    (ears : ((word M P V i B).ears)∈masks k ((word M P V i B).body))
    (side : k.val≠0 ∧ k.val≠2 ∨ ordinal W≤ordinal (reflected W)) : False := by
  have hit:=words_of M P V i B k kind ears side
  obtain ⟨C,back,sites⟩:=chart M P V i B hb k kind marked hit
  apply DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePay.ring M P hb hk C (i.cast hk) _ S three hit
  intro j
  rw [back,sites,shell_name M P V i j.val j.isLt]
  apply congrArg P.vertex
  apply Fin.ext
  change (j.val+i.val)%P.size=_
  simp only [DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePay.shifted,Bool.false_eq_true,ite_false,Fin.val_cast,Fin.val_add,hk,Nat.add_comm]

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineForward
