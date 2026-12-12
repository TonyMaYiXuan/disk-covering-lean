module

public import DiskCovering.N24.Lower.B14.LeafBill
public import DiskCovering.N24.Lower.B14.LeafBoundary

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafBill
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.LeafLayouts DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (site : Fin 24 ↪ Fin D.m) (hb : D.B=14)

private theorem original {k : ℕ} (real : HasOriginalFace D site k) :
    ∃ f : D.Face,f.val=(labels k).map site := by
  obtain ⟨a,b,c,f,ab,bc,rfl,shape⟩ := real
  have av := a.isLt
  have bv := b.isLt
  have cv := c.isLt
  have la : siteLabel (tripleCode a b c/576)=a := Fin.ext (by dsimp [siteLabel,tripleCode]; omega)
  have lb : siteLabel (tripleCode a b c/24%24)=b := Fin.ext (by dsimp [siteLabel,tripleCode]; omega)
  have lc : siteLabel (tripleCode a b c%24)=c := Fin.ext (by dsimp [siteLabel,tripleCode]; omega)
  exact ⟨f,by simp only [labels,la,lb,lc,Finset.map_insert,Finset.map_singleton,shape]⟩

def face (k : ℕ) : D.Face :=
  if h : ∃ f : D.Face,f.val=(labels k).map site then Classical.choose h
  else DiskCovering.N24.Lower.B14.M23Ledger.outer D ⟨0,by omega⟩

theorem face_eq {k : ℕ} (real : HasOriginalFace D site k) : (face D site hb k).val=(labels k).map site := by
  rw [face,dite_eq_left (original D site real)]
  exact Classical.choose_spec (original D site real)

theorem triangle (t : Triple) (valid : t.valid=true) (real : HasOriginalFace D site t.id) :
    (face D site hb t.id).val={site (siteLabel t.a),site (siteLabel t.b),site (siteLabel t.c)} := by
  obtain ⟨_,_,_,_,_,_,lab⟩ := of_decide_eq_true valid
  rw [face_eq D site hb real,lab];simp

def charge (q : LeafRow) (k : ℕ) := DiskCovering.N24.Lower.B14.LeafFaceCharge.amount D site q (face D site hb k)

theorem full {fs : List ℕ} (length : fs.length=32) (unique : (fs.map labels).Nodup)
    (real : ∀ k∈fs,HasOriginalFace D site k) (hm : D.m=24) (q : LeafRow) :
    (fs.map (charge D site hb q)).sum=∑ f : D.Face,DiskCovering.N24.Lower.B14.LeafFaceCharge.amount D site q f := by
  let locate (i : Fin fs.length) := face D site hb (fs.get i)
  have inj : Function.Injective locate := by
    intro a b e
    have eq := congrArg Subtype.val e
    change (face D site hb (fs.get a)).val=(face D site hb (fs.get b)).val at eq
    rw [face_eq D site hb (real _ (List.get_mem _ _)),face_eq D site hb (real _ (List.get_mem _ _))] at eq
    have s := Finset.map_injective site eq
    let A : Fin (fs.map labels).length := a.cast (List.length_map ..).symm
    let B : Fin (fs.map labels).length := b.cast (List.length_map ..).symm
    have e : (fs.map labels).get A=(fs.map labels).get B := by simpa [A,B] using s
    have same := congrArg Fin.val (List.nodup_iff_injective_get.mp unique e)
    exact Fin.ext same
  have same : Fintype.card (Fin fs.length)=Fintype.card D.Face := by
    have e := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half
    change (voronoiFaces D.center).card+D.B+2=2*D.m at e
    rw [Fintype.card_fin,Fintype.card_coe,length]
    change 32 = (voronoiFaces D.center).card
    omega
  let E := Equiv.ofBijective locate ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,same⟩)
  have sum := Equiv.sum_comp E (DiskCovering.N24.Lower.B14.LeafFaceCharge.amount D site q)
  have map : List.ofFn (fun i : Fin fs.length=>DiskCovering.N24.Lower.B14.LeafFaceCharge.amount D site q (locate i))=fs.map (charge D site hb q) := by
    apply List.ext_getElem <;> simp [locate,charge]
  rw [←map,Fin.sum_ofFn]
  exact sum

private theorem idx_role {q : LeafRow} {n : ℕ} (nb : n<24) {i : Fin 11} (ok : role n=i.val) :
    DiskCovering.N24.Lower.B14.LeafFaceCharge.idx q (siteLabel n)=q.indexWithOwner i := by
  by_cases ho : n<14
  · have num : i.val=10 := by simpa [role,ho] using ok.symm
    simp [DiskCovering.N24.Lower.B14.LeafFaceCharge.idx,siteLabel,Nat.mod_eq_of_lt nb,ho,DiskCovering.N24.Lower.B14.LeafRow.indexWithOwner,num]
  · have id : n-14=i.val := by simpa [role,ho] using ok
    have tiny : i.val<10 := by omega
    simp only [DiskCovering.N24.Lower.B14.LeafFaceCharge.idx,siteLabel,Nat.mod_eq_of_lt nb,DiskCovering.N24.Lower.B14.LeafRow.indexWithOwner,dite_eq_left (Nat.le_of_not_gt ho),dite_eq_left tiny]
    exact congrArg q.index (Fin.ext id)

theorem paid (hR : R≤comparisonRadius) {q : LeafRow} (ok : leafCheck DiskCovering.N24.Lower.B14.Leaf.actual q=true)
    {p : Payment} (valid : p.valid=true) (real : ∀ k∈p.faces,HasOriginalFace D site k) :
    (p.faces.map (charge D site hb q)).sum≤(termValue DiskCovering.N24.Lower.B14.Leaf.actual q p.t:ℝ)/10^12 := by
  let f := p.primary
  obtain ⟨both,tail⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨first,prices⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨aPrice,bPrice,cPrice⟩ := of_decide_eq_true prices
  obtain ⟨a24,b24,c24,ab,ac,bc,_⟩ := of_decide_eq_true first
  have F := triangle D site hb f first (real _ List.mem_cons_self)
  have separate {a b : ℕ} (la : a<24) (lb : b<24) (ne : a≠b) : siteLabel a≠siteLabel b :=
    fun e=>ne (by simpa only [siteLabel,Nat.mod_eq_of_lt la,Nat.mod_eq_of_lt lb] using congrArg Fin.val e)
  have ax := idx_role (q:=q) a24 aPrice
  have bx := idx_role (q:=q) b24 bPrice
  have cx := idx_role (q:=q) c24 cPrice
  cases owner : p.owner with
  | none =>
    rw [owner] at tail
    have single : p.t.paired=false := by simpa using tail
    have bound := DiskCovering.N24.Lower.B14.LeafFaceCharge.single D site hR ok F (separate a24 b24 ab) (separate a24 c24 ac) (separate b24 c24 bc)
    simpa only [Payment.faces,owner,Option.toList_none,List.map_nil,List.map_cons,List.sum_cons,List.sum_nil,
      add_zero,charge,f,ax,bx,cx,termValue,single,Bool.false_eq_true,ite_false] using bound
  | some e =>
    rw [owner] at tail
    obtain ⟨br,second⟩ := Bool.and_eq_true_iff.mp tail
    obtain ⟨paired,rg⟩ := Bool.and_eq_true_iff.mp br
    obtain ⟨a14,a22,b14,b22,e14⟩ := of_decide_eq_true rg
    let g : Triple := ⟨f.a,f.b,e⟩
    have M : g.id∈p.faces := by simp [Payment.faces,owner,Triple.id,g,f]
    have G := triangle D site hb g second (real _ M)
    have notDeep {v : ℕ} (h : v<22) : siteLabel v≠22 := by
      intro eq
      have k := congrArg Fin.val eq
      change v%24=22 at k
      omega
    have bound := DiskCovering.N24.Lower.B14.LeafFaceCharge.pair D site hR ok F G (separate a24 b24 ab) (separate a24 c24 ac)
      (separate b24 c24 bc) (separate (b := e) a24 (by omega) (by change p.primary.a ≠ e; omega))
      (separate (b := e) b24 (by omega) (by change p.primary.b ≠ e; omega))
      (notDeep a22) (notDeep b22) (by change e%24<14;omega)
    simpa only [Payment.faces,owner,Option.toList_some,List.map_nil,List.map_cons,List.sum_cons,List.sum_nil,
      add_zero,charge,f,g,Triple.id,ax,bx,cx,termValue,paired,ite_true] using bound

end
end DiskCovering.N24.Lower.B14.LeafBill
