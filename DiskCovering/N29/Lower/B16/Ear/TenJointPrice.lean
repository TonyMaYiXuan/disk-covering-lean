module

public import DiskCovering.N29.Lower.B16.Ear.TenKeys
public import DiskCovering.N29.Lower.B16.Ear.TenPathPrices

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed side η)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open Geometry.Basic (length vsub)
open DiskCovering.N29.Lower.Classification.B17Unit22 DiskCovering.N29.Lower.Classification.OriginalArea B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

theorem one_corner_at (B : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.Schedule) (valid : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.Valid B) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {x : Fin n} {f : Finset (Fin n)}
    (mf : f∈D.labels.1) (xf : x∈f) : area T d f+(B.rate:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x≤(B.solo:ℝ) := by
  have source:=corner_area M cap T pos mf xf
  have bound:=(DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.supports valid source.1.1.le source.1.2.le).1
  have face:=source.2
  linarith only [bound,face]

theorem one_corner (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {x : Fin n} {f : Finset (Fin n)}
    (mf : f∈D.labels.1) (xf : x∈f) : area T d f+5*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x/8≤20342/10000 := by
  have bound:=one_corner_at DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual_valid M cap T pos mf xf
  norm_num [DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual] at bound
  linarith only [bound]

theorem double_corner_at (B : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.Schedule) (valid : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.Valid B) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {x y : Fin n} {f : Finset (Fin n)}
    (mf : f∈D.labels.1) (xf : x∈f) (yf : y∈f) (ne : x≠y) :
    area T d f+(B.rate:ℝ)*(DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x+DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f y)≤(B.double:ℝ) := by
  have sz:=(D.incidences.faces _ mf).1
  have sub : ({x,y}:Finset (Fin n))⊆f:=Finset.insert_subset_iff.mpr ⟨xf,Finset.singleton_subset_iff.mpr yf⟩
  have h:=Finset.card_sdiff_add_card_eq_card sub
  rw [sz,Finset.card_pair ne] at h
  obtain ⟨z,rem⟩:=Finset.card_eq_one.mp (show (f\{x,y}).card=1 by omega)
  have zmem:=Finset.mem_sdiff.mp (rem.symm ▸ Finset.mem_singleton_self z : z∈f\{x,y})
  have n1 : z≠x:=fun e=>zmem.2 (e.symm ▸ Finset.mem_insert_self x {y})
  have n2 : z≠y:=fun e=>zmem.2 (e.symm ▸ Finset.mem_insert_of_mem (b := x) (Finset.mem_singleton_self y))
  have eq:=pos_three mf zmem.1 xf yf n1 n2 ne
  let θ:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z
  have apex:=corner_area M cap T pos mf zmem.1
  have paid:=(DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.supports valid apex.1.1.le apex.1.2.le).2.1
  have angles:=DiskCovering.N29.Lower.Classification.OriginalAngles.face D M mf
  have sum : (∑ u∈f,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f u)=θ+DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x+DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f y := by
    let val:=fun j=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f j
    change (∑ u∈f,val u)=val z+val x+val y
    calc
      _ = ∑ u∈({z,x,y}:Finset (Fin n)),val u := congrArg (fun g:Finset (Fin n)=>∑ u∈g,val u) eq.symm
      _ = _ := by simp [n1,n2,ne,add_assoc]
  rw [sum] at angles
  have orig : area T d f≤Real.sin (2*θ)/2+Real.sin θ:=apex.2
  rw [show DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x+DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f y=Real.pi-θ by linarith only [angles]]
  linarith only [paid,orig]

theorem double_corner (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {x y : Fin n} {f : Finset (Fin n)}
    (mf : f∈D.labels.1) (xf : x∈f) (yf : y∈f) (ne : x≠y) :
    area T d f+5*(DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x+DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f y)/8≤26811/10000 := by
  have bound:=double_corner_at DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual_valid M cap T pos mf xf yf ne
  norm_num [DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual] at bound
  linarith only [bound]

theorem one_pair_at (B : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.Schedule) (valid : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.Valid B) (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (frame : Frame P.size)
    (j : Fin P.size) {x : Fin n} (deepx : x∈deep D Q) (inside : x∈P.inside j) :
    area T d (P.inside j)+(B.rate:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (P.inside j) x+charged η T (outerFace P j)≤(B.joined:ℝ) := by
  let u:=P.vertices j;let v:=P.vertices (finRotate P.size j);let f:=P.inside j;let θ:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x;let φ:=phi P j
  have face:=(Finset.mem_filter.mp (P.inside_mem j)).1
  have ends:=P.inside_edge j
  have sh (t:Fin P.size) : x≠P.vertices t:=fun eq=>(Finset.mem_sdiff.mp deepx).2
    (eq.symm ▸ (P.vertex_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have uv : u≠v:=P.vertices.injective.ne (frame.1 j).1
  have same:=pos_three face inside ends.1 ends.2 (sh j) (sh _) uv
  have row : ({x,u,v}:Finset (Fin n))∈D.labels.1:=same.symm ▸ face
  obtain ⟨w,posD,w0,w1,ang,law,faceBound⟩:=DiskCovering.N29.Lower.Classification.AnnularPrice.original_apex D M cap T pos (sh j) (sh _) uv row
  let l:=length (vsub (p d u) (p d v))
  have move : θ=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d {x,u,v} x:=congrArg (fun g=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g x) same.symm
  change 0<l at posD
  rw [←move] at ang law faceBound
  change l=2*w*Real.sin θ at law
  change area T d {x,u,v}≤w^2*(Real.sin (2*θ)/2+Real.sin θ) at faceBound
  rw [same] at faceBound
  have cost:=DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter.endpoint_cap (k:=(B.rate:ℝ)) posD w0 w1 ang law
  change w^2*(Real.sin (2*θ)/2+Real.sin θ)+(B.rate:ℝ)*θ≤max (l*(1+Real.cos φ)/2+(B.rate:ℝ)*φ)
    (l*(1-Real.cos φ)/2+(B.rate:ℝ)*(Real.pi-φ)) at cost
  have outer:=outer_paid_at P η (by norm_num [η]) A M cap T pos frame j
  have joint:=actual_edge M cap face inside ends.1 ends.2 (sh j) (sh _) uv
  have sine : 2*Real.sin φ=l:=joint.side
  obtain ⟨acute,obtuse⟩:=(DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.supports valid outer.1 (by linarith only [outer.2.1,Real.pi_pos])).2.2 outer.2.1
  rw [Real.sin_two_mul] at acute
  have o : charged η T (outerFace P j)≤Real.sin φ+Real.sin (2*φ)/2-(16/25)*φ := by
    change area T d (outerFace P j)-(η:ℝ)*ownerAngle d (outerFace P j)≤_
    simpa only [g,η,Rat.cast_div,Rat.cast_ofNat] using outer.2.2
  rw [Real.sin_two_mul] at o
  rcases le_max_iff.mp cost with lower|upper
  · rw [←sine] at lower
    nlinarith only [lower,faceBound,o,acute]
  · rw [←sine] at upper
    nlinarith only [upper,faceBound,o,obtuse]

theorem one_pair (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (frame : Frame P.size)
    (j : Fin P.size) {x : Fin n} (deepx : x∈deep D Q) (inside : x∈P.inside j) :
    area T d (P.inside j)+5*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (P.inside j) x/8+charged η T (outerFace P j)≤25825/10000 := by
  have bound:=one_pair_at DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual_valid A M cap T pos frame j deepx inside
  norm_num [DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual] at bound
  linarith only [bound]

end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
