module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFaceOrientation
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount
public import DiskCovering.N30.Lower.B16.TwoFiveStars
import DiskCovering.N30.Lower.Classification.OwnerAreaBudget

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroDeficit
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length vsub)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.Rod (orient)
open B15.Annulus (Site)
open DiskCovering.N30.Lower.B17.BareCollar DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open B16.StarFaceGeometry DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (name : Site→Fin D.m)

private theorem cell_positive {a b c : Fin D.m} (F : D.Face)
    (e : (a,b)∈directedEdges (positiveTriangle F)) (hf : F.val={a,b,c}) :
    0<orient (D.center a) (D.center b) (D.center c):=by
  obtain ⟨z,hz,_,_,_,bz,az,o⟩:=directed_edge_owners D.normalizedCover F e
  have same : z=c:=by rw [hf] at hz;simpa [az.symm,bz.symm] using hz
  exact same ▸ o

private theorem original_amount {b : Bool} {F : D.Face} {f : Face}
    (verts : F.val=vertices D name f) (h : Carries D name b F f) :
    f.area (fun j=>Leaves.K9.LeafNineMount.mirror b (D.center (name j)))=D.rho^2*area F D.rho:=by
  let a:=name f.a;let v:=name f.b;let c:=name f.c
  have e:=h (f.a,f.b) (by simp [BareCollar.Face.edges])
  have ab : a≠v ∧ a≠c ∧ v≠c:=distinct_sites D name verts
  have original:=named_area (r:=D.rho) (f:=F) (z:=a) (a:=v) (b:=c)
    (by rw [verts];simp [a,vertices]) (by rw [verts];simp [v,vertices])
    (by rw [verts];simp [c,vertices]) ab.1 ab.2.1 ab.2.2
  rw [original]
  have positive:=Classification.OwnerAreaBudget.positive_radius D
  change F.val={a,v,c} at verts
  cases b
  · have sign:=cell_positive D F e verts
    rw [abs_of_pos sign]
    field_simp [positive.ne']
    dsimp [a,v,c,BareCollar.Face.area,Leaves.K9.LeafNineMount.mirror,orient,cross,vsub]
    ring
  · have rev:=cell_positive D F e (show F.val={v,a,c} by rw [verts,Finset.insert_comm a v])
    have eq : orient (D.center v) (D.center a) (D.center c)= -orient (D.center a) (D.center v) (D.center c):=by
      dsimp [orient,cross,vsub];ring
    rw [eq] at rev
    rw [abs_of_neg (by linarith only [rev])]
    field_simp [positive.ne']
    dsimp [a,v,c,BareCollar.Face.area,Leaves.K9.LeafNineMount.mirror,orient,cross,vsub]
    ring

/-- Every face of this original embedding pays the debit exactly once, with the
same global choice of reflection and its own actual restricted Voronoi witness. -/
theorem debit_on (T : Finset D.Face) (r : Fin 214) (F : Fin (faces r.val).length ↪ D.Face)
    (verts : ∀i,(F i).val=vertices D name ((faces r.val).get i))
    (core : ∀i,F i∈T) : (debit r.val:ℝ)≤∑f∈T,B16.TwoFiveStars.tax D.rho f:=by
  let fs:=faces r.val
  obtain ⟨b,oriented⟩:=orient_faces D name r F verts
  let z (j : Site):=Leaves.K9.LeafNineMount.mirror b (D.center (name j))
  have scaled (i : Fin fs.length) : (fs.get i).area z=D.rho^2*area (F i) D.rho:=
    original_amount D name (verts i) (oriented i)
  have covers : Covered fs z D.rho:=by
    intro f hf
    obtain ⟨i,rfl⟩:=List.mem_iff_get.mp hf
    refine ⟨Leaves.K9.LeafNineMount.mirror b (D.witness (F i)),?_⟩
    simp only [z,Leaves.K9.LeafNineMount.dist_mirror]
    refine ⟨?_, ?_, ?_⟩ <;> apply D.witness_rods <;> rw [verts i] <;> simp [vertices, fs]
  have bound:=face_deficit r z D.rho covers
  change (fs.map (fun f=>f.area z)).sum≤((fs.length:ℝ)*maximumArea-(debit r.val:ℝ))*D.rho^2 at bound
  have seq : fs.map (fun f=>f.area z)=List.ofFn (fun i : Fin fs.length=>D.rho^2*area (F i) D.rho):=by
    apply List.ext_getElem
    · simp
    · intro j h k
      have i : j<fs.length:=by simpa using h
      simpa only [List.getElem_map,List.getElem_ofFn,List.get_eq_getElem] using scaled ⟨j,i⟩
  rw [seq,List.sum_ofFn,←Finset.mul_sum] at bound
  have amt : (∑i,area (F i) D.rho)≤(fs.length:ℝ)*maximumArea-(debit r.val:ℝ):=by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (Classification.OwnerAreaBudget.positive_radius D))).mp
    simpa only [mul_comm (D.rho^2)] using bound
  have subset : Finset.univ.image F⊆T:=by
    rintro f hf;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf;exact core i
  have totals:=Finset.sum_le_sum_of_subset_of_nonneg (f:=B16.TwoFiveStars.tax D.rho) subset
    (fun f _ _=>B16.TwoFiveStars.tax_nonneg D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f)
  rw [Finset.sum_image F.injective.injOn] at totals
  change (∑ i : Fin fs.length, (B16.TwoFiveStars.maximumArea - area (F i) D.rho))≤∑f∈T,B16.TwoFiveStars.tax D.rho f at totals
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at totals
  change (fs.length:ℝ)*maximumArea-(∑i,area (F i) D.rho)≤∑f∈T,B16.TwoFiveStars.tax D.rho f at totals
  linarith only [amt,totals]

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroDeficit
