module

public import DiskCovering.N29.Lower.B16.K10.RecipeBank

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Area.Tax
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators
noncomputable section
variable {n k:ℕ} [NeZero k] {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {v o:Fin k→Fin n} {hb:(positiveOwners d).card=16}
variable {W:DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {hk:k=10}
theorem excludes (P:ShellPatch (positiveOwners d) Q D.labels.1) (sz:P.size=10) (q13:Q.card=13)
    (A:Full D Q v o) (Y:Measured A) (auto:Autonomous d m r D.labels Q) (M:CappedMinimum 29 n r d)
    (cap:r≤(Root.cap:ℝ)) (hn:n=29) (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (L:Placement D Q W hk):¬paid L.index:=by
  rintro ⟨j,cheap⟩
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  let u:ℝ:=(Root.cap:ℝ)
  let s:=u⁻¹
  have positive:0<u:=by norm_num [u,Root.cap]
  have sp:0<s:=inv_pos.mpr positive
  have su:s*u=1:=inv_mul_cancel₀ positive.ne'
  have unit:s*r≤1:=(mul_le_mul_of_nonneg_left cap sp.le).trans_eq su
  have floor:=lower P sz q13 A Y auto M cap hn hb T
  have small:r^2≤u^2:=sq_le_sq' (by linarith [M.covering.1]) cap
  have tax:=mul_le_mul_of_nonneg_left small (show (0:ℝ)≤10*(faceCap:ℝ) by norm_num [faceCap])
  have low:((137/5:ℝ)-10*(faceCap:ℝ))*u^2≤∑ f∈onBlock D.labels.1 Q,raw T d f:=by
    change (137/5:ℝ)*u^2-10*(faceCap:ℝ)*r^2≤_ at floor
    linarith only [floor,tax]
  have low':=mul_le_mul_of_nonneg_left low (sq_nonneg s)
  have cancel:s^2*(((137/5:ℝ)-10*(faceCap:ℝ))*u^2)=(137/5:ℝ)-10*(faceCap:ℝ):=by
    calc _=((137/5:ℝ)-10*(faceCap:ℝ))*(s*u)^2:=by ring
         _=_:=by rw [su];ring
  rw [cancel] at low'
  have objects:(∑ f∈source L.index,DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d (f.map L.label))=
      s^2*∑ f∈onBlock D.labels.1 Q,raw T d f:=by
    rw [←L.faces,Finset.sum_image (Finset.map_injective L.label).injOn,Finset.mul_sum]
    rfl
  have rows:=Finset.sum_le_sum (s:=source L.index) (fun f m=>at_face L j M sp unit T pos m)
  rw [Finset.sum_add_distrib,objects,balance P B L] at rows
  have pp:(∑ z:Fin 3,(deepp j z:ℝ)/100)=(234/100:ℝ):=by
    rw [←Finset.sum_div]
    congr 1
    exact_mod_cast sum_weights j
  rw [pp] at rows
  have limited:(∑ f∈source L.index,(fee (rank j f):ℝ))≤29000000000:=by exact_mod_cast cheap
  have payments:(∑ f∈source L.index,(fee (rank j f):ℝ)/10^9)≤29:=by
    rw [←Finset.sum_div];linarith only [limited]
  norm_num [faceCap] at low'
  linarith only [rows,payments,low',Real.pi_gt_d6]

theorem rejected (P:ShellPatch (positiveOwners d) Q D.labels.1) (sz:P.size=10) (q13:Q.card=13)
    (A:Full D Q v o) (Y:Measured A) (auto:Autonomous d m r D.labels Q) (M:CappedMinimum 29 n r d)
    (cap:r≤(Root.cap:ℝ)) (hn:n=29) (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (L:Placement D Q W hk):L.index∉ids:=
  fun mem=>excludes P sz q13 A Y auto M cap hn B L (signatures _ mem)
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Area.Tax
