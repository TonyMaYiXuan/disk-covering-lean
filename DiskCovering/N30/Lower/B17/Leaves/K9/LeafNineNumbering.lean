module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNumbering
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} (V : Roles M.diagram (p:=p) (x:=x)) (i : Fin P.size) (hb : M.diagram.B=17)

def name (n : ℕ) : Fin M.diagram.m :=
  if n<34 then DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand.owner M V (n-17) else if n=43 then x else site M P i (n-34)

include hb in
theorem owner_name (j : ℕ) : name M P V i (own j)=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand.owner M V j := by
  have under : 17+j%17<34:=by omega
  simp only [name,own,ite_eq_left under,Nat.add_sub_cancel_left]
  apply congrArg M.diagram.boundary.owner
  apply Fin.ext
  simp only [DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePorts.pin,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb,Nat.add_mod_mod]

theorem shell_name (j : ℕ) (hj : j<9) : name M P V i (34+j)=site M P i j:=by
  simp [name,show ¬34+j<34 by omega,show 34+j≠43 by omega]

theorem leaf_name : name M P V i 43=x:=rfl

def simplex (t : Triangle) : Prop := paid M (name M P V i t.1) (name M P V i t.2.1) (name M P V i t.2.2)

include hb in
theorem local_fan (s start len mask : ℕ)
    (each : ∀t<len,atom M (fun d=>DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand.owner M V (start+d)) (name M P V i s) mask t)
    {f : Triangle} (member : f∈fan s start len mask) : simplex M P V i f := by
  obtain ⟨d,dr,eq⟩:=List.mem_map.mp member
  have t:=List.mem_range.mp dr
  have h:=each d t
  dsimp only at eq
  by_cases yes:mask.testBit d=true
  · rw [ite_eq_left yes] at eq;subst f
    simpa only [simplex,owner_name M P V i hb,atom,ite_eq_left yes,Nat.add_assoc] using h
  by_cases prior:0<d ∧ mask.testBit (d-1)=true
  · rw [ite_eq_right yes,ite_eq_left prior] at eq;subst f
    simpa only [simplex,owner_name M P V i hb,atom,ite_eq_right yes,ite_eq_left prior,
      show start+d-1=start+(d-1) by omega,Nat.add_assoc] using h
  · rw [ite_eq_right yes,ite_eq_right prior] at eq;subst f
    simpa only [simplex,owner_name M P V i hb,atom,ite_eq_right yes,ite_eq_right prior,Nat.add_assoc] using h

variable (B : Band M P V 8 i)
def word : Word:=⟨List.ofFn B.width,List.ofFn B.mask⟩

include B in
private theorem actual_shell_zero : site M P i 0=p:=by
  change P.vertex (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.advance M P i 0)=p
  rw [show DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.advance M P i 0=i by
    apply Fin.ext;change (0+i.val)%P.size=i.val;simp [Nat.mod_eq_of_lt i.isLt]]
  exact B.root

theorem original_at (j : ℕ) (hj : j<8) : name M P V i (shell 9 (j+3))=site M P i (j+1):=by
  have w : j+3<11:=by omega
  have pos : j+3=(j+1)+2:=by omega
  rw [shell,Nat.mod_eq_of_lt w,pos]
  exact shell_name M P V i _ (by omega)

include B in
theorem original_after (j : ℕ) (hj : j≤8) :
    name M P V i (shell 9 (j+3))=site M P i (j+1):=by
  by_cases less:j<8
  · exact original_at M P V i j less
  · have eq : j=8:=by omega
    subst j
    change name M P V i (34+0)=site M P i 9
    rw [shell_name M P V i 0 (by decide),actual_shell_zero M P V i B,B.close]

include hb in
/-- The original positive faces before reflection, with prices numbered by the true
cyclic parent site. All rows use the same center and the same switches. -/
theorem all_raw_faces (t : Triangle)
    (hit : t∈rawExterior 9 [V.l,V.q,V.r] B.leafMask (word M P V i B)) : simplex M P V i t := by
  let L:=V.l
  let Q:=V.q
  let R:=V.r
  let w:=List.ofFn B.width
  let ms:=List.ofFn B.mask
  let m:=L+Q+R
  let ns:=L::Q::R::w
  let cuts:=0::B.leafMask::0::ms
  have nr : name M P V i (shell 9 0)=p:=(shell_name M P V i 0 (by decide)).trans (actual_shell_zero M P V i B)
  have nx : name M P V i (shell 9 1)=x:=rfl
  have n2 : name M P V i (shell 9 2)=p:=nr
  have start (j : ℕ) : (ns.take (j+3)).sum=m+DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.countWidth B.width j:=by
    simp [ns,m,L,Q,R,w,DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.countWidth,B15.Annulus.countBefore,Nat.add_assoc]
  have data {j n : ℕ} (h : (n,j)∈ns.zipIdx) :
      (j=0 ∧ n=L) ∨ (j=1 ∧ n=Q) ∨ (j=2 ∧ n=R) ∨
        ∃v : Fin 8,j=v.val+3 ∧ n=B.width v:=by
    have found:=List.mk_mem_zipIdx_iff_getElem?.mp h
    have len:=(List.mem_zipIdx' h).1
    have top : j<11:=by simpa [ns,w] using len
    cases j with
    | zero=>left;exact ⟨rfl,(Option.some.inj found).symm⟩
    | succ j=>
      cases j with
      | zero=>right;left;exact ⟨rfl,(Option.some.inj found).symm⟩
      | succ j=>
        cases j with
        | zero=>right;right;left;exact ⟨rfl,(Option.some.inj found).symm⟩
        | succ j=>
          let v : Fin 8:=⟨j,by omega⟩
          refine Or.inr (Or.inr (Or.inr ⟨v,rfl,?_⟩))
          dsimp only [ns,w] at found
          simp only [List.getElem?_cons_succ,List.getElem?_ofFn,dite_eq_left (show j<8 by omega),Option.some.injEq] at found
          exact found.symm
  change t∈(ns.zipIdx.flatMap (fun (n,j)=>fan (shell 9 j) ((ns.take j).sum) n (cuts.getD j 0))++
    ns.zipIdx.map (fun (_,j)=>(shell 9 j,own ((ns.take (j+1)).sum),shell 9 (j+1)))) at hit
  rcases List.mem_append.mp hit with fanRow|rimRow
  · obtain ⟨⟨n,j⟩,atJ,within⟩:=List.mem_flatMap.mp fanRow
    apply local_fan M P V i hb _ _ _ _ _ within
    rcases data atJ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨v,rfl,rfl⟩
    · intro d lt
      simpa [ns,cuts,atom,nr] using B.prefix d lt
    · intro d lt
      simpa [ns,cuts,nx,L] using B.leaf d lt
    · intro d lt
      simpa [ns,cuts,atom,n2,L,Q,Nat.add_assoc] using B.suffix d lt
    · have cm : cuts.getD (v.val+3) 0=B.mask v:=by
        simp only [cuts,ms,List.getD_eq_getElem?_getD,List.getElem?_cons_succ,List.getElem?_ofFn,dite_eq_left v.isLt,Option.getD_some]
      rw [cm,start,original_at M P V i _ v.isLt]
      exact B.body v
  · obtain ⟨⟨n,j⟩,atJ,rfl⟩:=List.mem_map.mp rimRow
    dsimp only [simplex]
    rw [owner_name M P V i hb]
    rcases data atJ with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨v,rfl,_⟩
    · simpa [ns,nr,nx] using B.enter
    · simpa [ns,nx,n2] using B.leave
    · have a:=B.rim 0 (by decide)
      simpa [ns,DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.countWidth,B15.Annulus.countBefore,n2,actual_shell_zero M P V i B,
        original_at M P V i 0 (by decide),L,Q,R,Nat.add_assoc] using a
    · rw [original_at M P V i _ v.isLt,show v.val+3+1=(v.val+1)+3 by omega,start,
        original_after M P V i B _ (by omega)]
      exact B.rim (v.val+1) (by omega)

include hb in
theorem all_faces (k : Fin 4) (kind : role k=[V.l,V.q,V.r])
    (marked : (if k.val=3 then 1 else 0)=B.leafMask) (t : Triangle)
    (hit : t∈exterior 9 k (word M P V i B)) : simplex M P V i t :=
  all_raw_faces M P V i hb B t (by simpa only [exterior,kind,marked] using hit)

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNumbering
