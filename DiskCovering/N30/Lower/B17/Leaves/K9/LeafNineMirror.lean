module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineForward
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineForward

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNumbering
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Fin.NatCast

def label (m n : ℕ) : ℕ :=
  if n<34 then own (17+m-(n-17)%17) else if n=43 then 43 else 34+(9-(n-34)%9)%9

def turn (t : Triangle) : Triangle:=(t.2.1,t.2.2,t.1)
def src (m : ℕ) (t : Triangle) : Triangle:=(label m t.2.1,label m t.1,label m t.2.2)

def «matches» (m : ℕ) (t u : Triangle) : Bool :=
  let r:=src m t
  decide (u=r ∨ u=turn r ∨ u=turn (turn r))

def mirrorCheck (k : ℕ) (w : Word) : Bool:=
  let m:=(role k).sum
  let rows:=rawExterior 9 (role k).reverse (if k=3 then 2 else 0) (reflected w)
  (exterior 9 k w).all (fun t=>rows.any («matches» m t))

set_option maxRecDepth 4096 in
private theorem checked : ∀k : Fin 4,(words 9 k).all (mirrorCheck k)=true:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} (V : Roles M.diagram (p:=p) (x:=x)) (i : Fin P.size) (hb : M.diagram.B=17)
variable (B : Band M P V 8 i)

private theorem memberships {t u : Triangle} {m : ℕ} {v : ℕ} (yes : «matches» m t u=true)
    (hv : v∈[t.1,t.2.1,t.2.2]) : label m v∈[u.1,u.2.1,u.2.2] := by
  have e:=of_decide_eq_true (show decide (_ ∨ _ ∨ _)=true from yes)
  rcases e with rfl|rfl|rfl <;> simp only [src,turn,List.mem_cons,List.not_mem_nil,or_false] at hv ⊢ <;>
    rcases hv with rfl|rfl|rfl <;> tauto

private theorem phase (m : ℕ) : (path D V.a m).cast hb=V.a.cast hb+(m:Fin 17) := by
  apply Fin.ext
  simp only [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_cast,Fin.val_add,
    Fin.coe_natCast_eq_mod,hb,Nat.add_mod_mod]

theorem owners (m : ℕ) (j : Fin 17) :
    name M P V i (label m (17+j.val))=M.diagram.boundary.owner (ownerIndex D hb ((path D V.a m).cast hb) true j):=by
  have lim:=j.isLt
  rw [label,ite_eq_left (by omega),Nat.add_sub_cancel_left,Nat.mod_eq_of_lt lim,owner_name M P V i hb]
  apply congrArg M.diagram.boundary.owner
  apply (finCongr hb).injective
  change (path D V.a (17+m-j.val)).cast hb=_
  rw [phase M V hb,ownerIndex,ite_eq_left rfl]
  simp only [finCongr_apply,Fin.cast_cast,Fin.cast_refl,phase M V hb]
  have plus : ((17+m-j.val:ℕ):Fin 17)+(j.val:Fin 17)=(m:Fin 17):=by
    rw [←Nat.cast_add,Nat.sub_add_cancel (by omega : j.val≤17+m),Nat.cast_add]
    simp
  have reduced : ((j.val:ℕ):Fin 17)=j:=by apply Fin.ext;simp
  rw [reduced] at plus
  apply eq_sub_iff_add_eq.mpr
  rw [add_assoc,plus]

theorem chart (k : Fin 4) (w : Word) (found : w∈words 9 k)
    (kind : (role k).reverse=[V.l,V.q,V.r]) (ear : (if k.val=3 then 2 else 0)=B.leafMask)
    (body : reflected w=word M P V i B) :
    ∃C : Chart D hb (ringSource 9 k w),C.back=true ∧ C.site=(name M P V i ∘ label (role k).sum) := by
  let m:=(role k).sum
  let rs:=rawExterior 9 [V.l,V.q,V.r] B.leafMask (word M P V i B)
  let s:=ringSource 9 k w
  let ns:=name M P V i
  have check:=List.all_eq_true.mp (checked k) w found
  change (s.faces.all (fun t=>(rawExterior 9 (role k).reverse (if k.val=3 then 2 else 0) (reflected w)).any
    («matches» m t)))=true at check
  rw [kind,ear,body] at check
  have choose (t : Triangle) (hit : t∈s.faces) :
      ∃f : M.diagram.Face,∀v∈[t.1,t.2.1,t.2.2],ns (label m v)∈f.val:=by
    obtain ⟨u,ur,ok⟩:=List.any_eq_true.mp (List.all_eq_true.mp check t hit)
    obtain ⟨F⟩:=all_raw_faces M P V i hb B u ur
    refine ⟨F.face,?_⟩
    intro v hv
    have e:=memberships ok hv
    rw [F.labels]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with e|e|e <;> rw [e] <;> simp [ns]
  let faceAt (j : ℕ) := if h:j<s.faces.length then (choose (s.faces.get ⟨j,h⟩) (s.faces.get_mem _)).choose else P.outsideFace i
  have fits:=Bool.and_eq_true_iff.mp (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineForward.extent_at k w found)
  obtain ⟨first,last⟩:=of_decide_eq_true fits.1
  refine ⟨⟨(path D V.a m).cast hb,true,first,last,ns ∘ label m,owners M P V i hb m,faceAt,?_⟩,rfl,rfl⟩
  intro t j atJ v vert
  have lim:=(List.mem_zipIdx' atJ).1
  have eq:=List.mk_mem_zipIdx_iff_getElem?.mp atJ
  rw [List.getElem?_eq_getElem lim] at eq
  have tj : s.faces.get ⟨j,lim⟩=t:=Option.some.inj eq
  subst t
  have b:=of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp fits.2 _ (s.faces.get_mem ⟨j,lim⟩)) v vert)
  exact ⟨b.1,b.2,by dsimp only [faceAt]; rw [dite_eq_left lim]; exact (choose (s.faces.get ⟨j,lim⟩) (s.faces.get_mem _)).choose_spec v vert⟩

include hb in
theorem ring (hk : P.size=9) (S : Classification.OriginalShape.Shape M P) (three : (deepSites M.diagram.center).card=3)
    (k : Fin 4) (w : Word) (found : w∈words 9 k) (kind : (role k).reverse=[V.l,V.q,V.r])
    (ear : (if k.val=3 then 2 else 0)=B.leafMask) (body : reflected w=word M P V i B) : False := by
  obtain ⟨C,back,sites⟩:=chart M P V i hb B k w found kind ear body
  apply DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePay.ring M P hb hk C (i.cast hk) _ S three found
  intro j
  rw [back,sites,Function.comp_apply]
  have lim:=j.isLt
  rw [label,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left,Nat.mod_eq_of_lt lim,
    shell_name M P V i _ (Nat.mod_lt _ (by decide))]
  apply congrArg P.vertex
  apply Fin.ext
  change ((9-j.val)%9+i.val)%P.size=_
  simp only [DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePay.shifted,ite_true,Fin.val_cast,Fin.val_sub,hk]
  have range : i.val<9:=hk ▸ i.isLt
  omega

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror
