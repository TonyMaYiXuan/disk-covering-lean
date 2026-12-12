module

public import DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.Ear

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
open SevenArc.SeventeenProfile (nine_ear_free)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.TwoFiveStars

private theorem nine_graph_cases : ∀ a b c : Fin 8,∀ e : Fin 4,5≤a.val → 5≤b.val → 5≤c.val → 2≤e.val →
    a.val+b.val+c.val+(if e.val=3 then 1 else 0)=13+2*e.val →
    (e.val=2 ∧ (({a.val,b.val,c.val}:Finset ℕ)={5,7} ∨ ({a.val,b.val,c.val}:Finset ℕ)={5,6})) ∨
    (e.val=3 ∧ (({a.val,b.val,c.val}:Finset ℕ)={5,6,7} ∨ ({a.val,b.val,c.val}:Finset ℕ)={6})) := by
  intro a b c e ha hb hc he hsum
  have ha' : a.val = 5 ∨ a.val = 6 ∨ a.val = 7 := by omega
  have hb' : b.val = 5 ∨ b.val = 6 ∨ b.val = 7 := by omega
  have hc' : c.val = 5 ∨ c.val = 6 ∨ c.val = 7 := by omega
  have he' : e.val = 2 ∨ e.val = 3 := by omega
  rcases he' with he' | he'
  · left
    refine ⟨he', ?_⟩
    rw [he'] at hsum
    simp only [show ¬(2 = 3) by decide, ite_false] at hsum
    rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' <;> rcases hc' with hc' | hc' | hc' <;>
      rw [ha', hb', hc'] at hsum ⊢
    all_goals first
      | omega
      | (left; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      | (right; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · right
    refine ⟨he', ?_⟩
    rw [he'] at hsum
    simp only [ite_true] at hsum
    rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' <;> rcases hc' with hc' | hc' | hc' <;>
      rw [ha', hb', hc'] at hsum ⊢
    all_goals first
      | omega
      | (left; first | rfl | (ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
      | (right; rfl)

open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem isolated_five {x y z : Fin D.m} (dx : x∈deepSites D.center) (dy : y∈deepSites D.center)
    (dz : z∈deepSites D.center) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (ax : (neighbors D.center x).card=5) (ay : (neighbors D.center y).card=5)
    (az : (neighbors D.center z).card=5)
    (noX : ¬VoronoiAdjacent D.center x z) (noY : ¬VoronoiAdjacent D.center y z) :
    81/100<Outer.SeventeenProfile.coreTax D := by
  let F:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x∪DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center y
  let G:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center z
  have interior {u : Fin D.m} (h : u∈deepSites D.center) := mem_interiorSites.mp (Finset.mem_sdiff.mp h).1
  have cost:=union_tax D.normalizedCover (DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D) (interior dx) (interior dy) xy ax ay
  have zcost:=single D.normalizedCover (DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D) (interior dz) az
  have dis : Disjoint F G:=by
    apply Finset.disjoint_left.mpr
    intro f hf hg
    have zf:=(mem_star _ _).mp hg
    rcases Finset.mem_union.mp hf with a|b
    · exact noX (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f xz ((mem_star _ _).mp a) zf)
    · exact noY (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f yz ((mem_star _ _).mp b) zf)
  have incl : F∪G⊆layer D (interiorSites D.center) 3:=by
    intro f hf
    rcases Finset.mem_union.mp hf with ab|c
    · rcases Finset.mem_union.mp ab with a|b
      · exact at_deep D dx ((mem_star _ _).mp a)
      · exact at_deep D dy ((mem_star _ _).mp b)
    · exact at_deep D dz ((mem_star _ _).mp c)
  have all:=Finset.sum_le_sum_of_subset_of_nonneg (f:=tax D.rho) incl
    (fun f _ _=>tax_nonneg D.normalizedCover (DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D) f)
  change (∑ f∈F∪G,tax D.rho f)≤Outer.SeventeenProfile.coreTax D at all
  rw [Finset.sum_union dis] at all
  change 54/100<∑ f∈F,tax D.rho f at cost
  change 27/100<∑ f∈G,tax D.rho f at zcost
  linarith only [cost,zcost,all]

def degreeValues (x y z : Fin D.m) : Finset ℕ :=
  {(neighbors D.center x).card,(neighbors D.center y).card,(neighbors D.center z).card}

def NineGraph {ρ : ℝ} (M : StrictModel ρ) : Prop :=
  ∀ P : Data M.diagram.center (originalBlock M.root),P.size=9 →
    ∀ x y z : Fin M.diagram.m,x≠y → x≠z → y≠z → deepSites M.diagram.center={x,y,z} →
      (edgeCount M.diagram x y z=2 ∧ (degreeValues M.diagram x y z={5,7} ∨ degreeValues M.diagram x y z={5,6})) ∨
      (edgeCount M.diagram x y z=3 ∧ (degreeValues M.diagram x y z={5,6,7} ∨ degreeValues M.diagram x y z={6}))

theorem nine_graph {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=29) (hb : M.diagram.B=17) : NineGraph M := by
  intro P size x y z xy xz yz deep
  let D:=M.diagram
  let d:=fun a : Fin D.m=>(neighbors D.center a).card
  obtain ⟨hall,_,T,_,cnt,_,_,upper⟩:=physical M hm hb
  have eq:=T.size_eq_shell_card.trans P.size_eq_shell_card.symm
  have face : (layer D (interiorSites D.center) 3).card=13:=by dsimp only [D]; rw [core_card,←hall]; omega
  have tax:=Outer.SeventeenProfile.tax_limit M hm hb P hall (by omega) (Or.inl size)
  rw [size,ite_eq_left rfl] at tax
  have pos : 0≤(Outer.SeventeenProfile.ears D:ℝ)*(51/100):=by positivity
  have maxTax : Outer.SeventeenProfile.coreTax D<657/1000:=by linarith only [tax,pos]
  have bounded (u : Fin D.m) (hu : u∈deepSites D.center) : 5≤d u ∧ d u≤7:=by
    have lo:=interior_degree_at_least_four D.normalizedCover D.prepared.private_points u
      (mem_interiorSites.mp (Finset.mem_sdiff.mp hu).1)
    have hi:=upper u hu
    have fee:=(Outer.SeventeenProfile.star_le_core D hu).trans_lt maxTax
    change (B16.Individual.StarPayments.credit (d u):ℝ)/1000<657/1000 at fee
    change 4≤d u at lo
    change d u≤8 at hi
    have v : d u≠4 ∧ d u≠8:=by
      constructor <;> intro e <;> rw [e] at fee <;> norm_num [B16.Individual.StarPayments.credit] at fee
    omega
  have dx : x∈deepSites D.center:=by rw [deep]; simp
  have dy : y∈deepSites D.center:=by rw [deep]; simp
  have dz : z∈deepSites D.center:=by rw [deep]; simp
  obtain ⟨lx,ux⟩:=bounded x dx
  obtain ⟨ly,uy⟩:=bounded y dy
  obtain ⟨lz,uz⟩:=bounded z dz
  have count:=triple_census D xy xz yz deep
  rw [nine_ear_free M hm hb P size,Finset.card_empty,zero_add,face] at count
  change d x+d y+d z+_=13+2*edgeCount D x y z at count
  have upperEdges : edgeCount D x y z≤3:=by unfold edgeCount; split_ifs <;> decide
  have connected : 2≤edgeCount D x y z:=by
    by_contra! small
    rw [ite_eq_right (by omega : edgeCount D x y z≠3)] at count
    have one : edgeCount D x y z=1:=by omega
    have ax : d x=5:=by omega
    have ay : d y=5:=by omega
    have az : d z=5:=by omega
    have reject : 81/100<Outer.SeventeenProfile.coreTax D:=by
      by_cases a : VoronoiAdjacent D.center x y
      · have missing : ¬VoronoiAdjacent D.center x z ∧ ¬VoronoiAdjacent D.center y z := by
          unfold edgeCount at one
          split_ifs at one <;> simp_all
        exact isolated_five D dx dy dz xy xz yz ax ay az missing.1 missing.2
      · by_cases b : VoronoiAdjacent D.center x z
        · have c : ¬VoronoiAdjacent D.center z y:=by
            intro yes
            have h:=DiskCovering.N30.Lower.Classification.TwoDeepEdge.symmetry yes
            simp [edgeCount,a,b,h] at one
          exact isolated_five D dx dz dy xz xy yz.symm ax az ay a c
        · exact isolated_five D dy dz dx yz xy.symm xz.symm ay az ax
            (fun h=>a (DiskCovering.N30.Lower.Classification.TwoDeepEdge.symmetry h)) (fun h=>b (DiskCovering.N30.Lower.Classification.TwoDeepEdge.symmetry h))
    linarith only [maxTax,reject]
  exact nine_graph_cases ⟨d x,by omega⟩ ⟨d y,by omega⟩ ⟨d z,by omega⟩ ⟨edgeCount D x y z,by omega⟩ lx ly lz connected count

end
end DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
