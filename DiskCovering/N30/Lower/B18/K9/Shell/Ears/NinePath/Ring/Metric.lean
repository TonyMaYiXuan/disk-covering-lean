module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.SiteWeights

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length_vsub_swap)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan B15.PositiveCells.ShellFan B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section

structure Metric (g : Fin 9→ℕ) (p : Fin 3) where
  volume : Mesh.Tri→ℝ
  corner : Mesh.Tri→ℕ→ℝ
  side : ℕ×ℕ→ℝ
  gap : Fin 18→ℝ
  wedge : Fin 18→ℝ
  first : Fin 18→ℝ
  last : Fin 18→ℝ
  face : ∀t∈triangles g p,∀ (x y z : ℕ),x∈t.names → y∈t.names → z∈t.names → x≠y → x≠z → y≠z →
    ∀r : Faces.Row,r∈Faces.bank.val →
    volume t+rate r.wx*corner t x+rate r.wy*corner t y+rate r.wz*corner t z+
      rate r.kx*side (pair y z)+rate r.ky*side (pair x z)+rate r.kz*side (pair x y)≤(r.fare:ℝ)/1000000
  edge : ∀j∈live,∀r : Edges.Row,r∈Edges.bank.val → r.cut=large j →
    ((r.l=true → j=0) → (r.r=true → after j=0) →
      rate r.m*gap j-wedge j-rate r.a*first j-rate r.b*last j-rate r.k*side (pair j.val (after j).val)≤(r.bound:ℝ)/1000000) ∧
    ((r.l=true → after j=0) → (r.r=true → j=0) →
      rate r.m*gap j-wedge j-rate r.b*first j-rate r.a*last j-rate r.k*side (pair j.val (after j).val)≤(r.bound:ℝ)/1000000)
  total : ∀(m : ℝ) (w : ℕ→ℝ),
    (∑t∈triangles g p,(volume t+∑i∈t.names,w i*corner t i))+
      (∑j∈live,(m*gap j-wedge j-(w j.val*first j+w (after j).val*last j)))=2*Real.pi*(m+∑i∈inner,w i)

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable {whole : originalBlock M.root=Q M.diagram} {span : MixedSpan M.diagram} {A : TwoCuts M.diagram span}
variable {C : Slots M P whole A} {hk : P.size=9} (K : CoreChart C hk)

private theorem raw_edge (hb : M.diagram.B=18) (j : Fin 18) :
    let D:=M.diagram
    let i:=outer C j
    let k:=outer C (after j)
    Edge (large j) (turn D i k) (eta D i k) (eta D k i) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.wedge D i k) (square D i k)
      (outerRadius D i) (outerRadius D k):=by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  dsimp only
  by_cases cut : j=0 ∨ j=16
  · have old : outer C (after j)=N D (N D (outer C j)):=by
      rw [shift C hb,shift C hb,after,ite_eq_left cut]; congr 1; rcases cut with rfl|rfl <;> rfl
    simp only [large,decide_eq_true cut,old]
    have actual : outer C j=A.i ∨ outer C j=A.j:=by
      rcases near C hb with ⟨i,k⟩|⟨i,k⟩ <;> rcases cut with rfl|rfl <;> simp [i,k]
    rcases actual with e|e
    · have eq : edgeTurn D A.i+edgeTurn D (N D A.i)=turn D A.i (N D (N D A.i)):=Classification.OwnerTriangle.double_angle D A.i hU
      rw [e,←eq];exact cut_edge D hU A.first
    · have eq : edgeTurn D A.j+edgeTurn D (N D A.j)=turn D A.j (N D (N D A.j)):=Classification.OwnerTriangle.double_angle D A.j hU
      rw [e,←eq];exact cut_edge D hU A.second
  · have old : outer C (after j)=N D (outer C j):=by rw [shift C hb,after,ite_eq_right cut]
    simp only [large,decide_eq_false cut,old]
    have g : edgeTurn D (outer C j)=turn D (outer C j) (N D (outer C j)):=ite_eq_left (Classification.OwnerEdgeGeometry.owner_gap_positive D _).le
    rw [←g];exact ordinary_edge D hU _

private theorem raw_square (u v : ℕ) :
    DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq M.diagram (source K (pair u v).1) (source K (pair u v).2)=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq M.diagram (source K v) (source K u):=by
  by_cases h : u≤v
  · simp only [pair,min_eq_left h,max_eq_right h]
    simp only [DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq];rw [length_vsub_swap (M.diagram.center (source K u)) (M.diagram.center (source K v))]
  · simp only [pair,min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h)]

theorem realize (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2) : Nonempty (Metric K.g K.p):=by
  let D:=M.diagram;let f:=originalFace K hb two;let O':=outer C
  let d:=fun e : ℕ×ℕ=>DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (source K e.1) (source K e.2)/4
  let i:=fun j : Fin 18=>O' (after j)
  refine ⟨⟨fun t=>area (f t) upperRadius,fun t v=>angleAt (source K v) (f t),d,
    fun j=>turn D (O' j) (i j),fun j=>DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.wedge D (O' j) (i j),
    fun j=>eta D (O' j) (i j),fun j=>eta D (i j) (O' j),?_,?_,?_⟩⟩
  · intro t ht x y z xt yt zt xy xz yz r member
    obtain ⟨liveT,names⟩:=face_at K hb two t ht
    have eq : (f t).val=t.names.image (source K):=by simpa only [Mesh.Tri.names,Finset.image_insert,Finset.image_singleton,labels] using names
    have here {v : ℕ} (hv : v∈t.names):source K v∈(f t).val:=eq.symm ▸ Finset.mem_image_of_mem _ hv
    have lim {v : ℕ} (hv : v∈t.names) : v<30:=by
      obtain ⟨a,b,c,_⟩:=(Mesh.shape K.legal).1 t (List.mem_toFinset.mp ht)
      rcases (show v=t.a ∨ v=t.b ∨ v=t.c by simpa only [Mesh.Tri.names,Finset.mem_insert,Finset.mem_singleton] using hv) with rfl|rfl|rfl <;> assumption
    have inj {u v : ℕ} (hu : u∈t.names) (hv : v∈t.names) (n : u≠v) : source K u≠source K v:=
      fun e=>n (source_eq_of_lt K hb (lim hu) (lim hv) e)
    have pay:=K.prices r member (f t) liveT _ _ _ (here xt) (here yt) (here zt) (inj xt yt xy) (inj xt zt xz) (inj yt zt yz)
    dsimp only [d]
    have swap : pair x z=pair z x:=by simp only [pair,min_comm x z,max_comm x z]
    rw [swap,raw_square K y z,raw_square K z x,raw_square K x y]
    linarith only [pay]
  · intro j _ r member cut
    have E:=raw_edge (C:=C) hb j
    dsimp only at E
    rw [←cut] at E
    have cap {k : Fin 18} (h : k=0) : outerRadius D (O' k)≤3.805:=by subst k;exact common_radius C hm hb two
    have side : d (pair j.val (after j).val)=square D (O' j) (i j):=by
      dsimp only [d];rw [raw_square K,outer_source K j,outer_source K (after j)];rfl
    constructor
    · intro a b
      have bound:=Edges.paid r member E (fun h=>cap (a h)) (fun h=>cap (b h))
      rw [side];dsimp only [Edges.Row.p,rate] at bound ⊢;push_cast at bound;exact bound
    · intro a b
      have bound:=Edges.paid r member E.mirror (fun h=>cap (a h)) (fun h=>cap (b h))
      rw [side]
      dsimp only [Edges.Row.p,rate] at bound ⊢;push_cast at bound;linarith only [bound]
  · intro m w
    let W:=weight K hm hb w
    have B:=balance D A (D.rho_lt.trans radius_lt_upperRadius) m W (fun j=>W (O D j)) (fun _=>0) (fun _=>by norm_num)
    simp only [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.trace,Finset.sum_const_zero,add_zero,sub_zero] at B
    rw [raw_boundary C hb,←replace_faces K hm hb two,sum_inner K hm hb w] at B
    have outerW (j : Fin 18): W (O D (outer C j))=w j.val:=by
      rw [←outer_source K j];exact weight_at K hm hb w j.val (by omega)
    simp_rw [outerW] at B
    refine Eq.trans (congrArg (·+_) (Finset.sum_congr rfl (fun t ht=>?_))) B
    rw [face_angles K hm hb two w t ht]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
