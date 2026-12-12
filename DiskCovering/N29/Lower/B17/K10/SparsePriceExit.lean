module

public import DiskCovering.N29.Lower.B17.K10.SparseDual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {src : Central.Classification.SeventeenCentral.Catalog.Root}
variable {T : Placed D src}

def budget (f : PriceForm) :=
  decide (((pathCharge f.priced:ℚ)+f.ownerCoefficient*39*ownerFaceArea)*upperBound^2+f.diagonal.sum<f.coefficient*areaFloor)

def routes (f : PriceForm) (es : List (Nat×Nat)) (paths : List Nat) :=
  decide (paths.length=f.priced.length) && f.priced.zipIdx.all (fun z=>checkPath es z.1 (paths.getD z.2 0))

attribute [local irreducible] Central.Classification.SeventeenCentral.SourceRods.rods in
theorem paths_pay (P : Drawn T) (hr : 0≤r) {f : PriceForm} {codes : List Nat}
    (ok : routes f (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.edges T.pattern (ear src) T.word) codes=true) :
    energy P.points f.priced≤(pathCharge f.priced:ℝ)*r^2 := by
  have all:= (Bool.and_eq_true_iff.mp ok).2
  apply priced_energy_bound hr
  intro e m;obtain ⟨i,hi⟩:=List.mem_iff_getElem?.mp m
  have per:=List.all_eq_true.mp all (e,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
  apply checkPath_sound hr _ per
  intro uv u
  exact P.bounds uv (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.mem_edges (k := T.pattern) (e := ear src) (w := T.word) (uv := uv) |>.mp u)

variable {sheet : Central.Classification.SeventeenCentral.SourceRods.Word} {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout D sheet}
theorem exclude_from_lower (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (f : PriceForm)
    (form : (f.coefficient:ℝ)*cycleArea P.points 0 ≤ energy P.points f.priced+
      (f.ownerCoefficient:ℝ)*cycleArea P.points 17+(f.diagonal.sum:ℝ)) (bill : budget f=true) (paths : energy P.points f.priced≤(pathCharge f.priced:ℝ)*r^2) : False := by
  have o:=owner_upper_general P L
  have area:=area_from_physical_gaps P.winds
  have paid : ((pathCharge f.priced:ℝ)+(f.ownerCoefficient:ℝ)*39*(ownerFaceArea:ℝ))*(upperBound:ℝ)^2+
      (f.diagonal.sum:ℝ)<(f.coefficient:ℝ)*(areaFloor:ℝ) := by
    have rational : ((pathCharge f.priced : ℚ) + f.ownerCoefficient * 39 * ownerFaceArea) *
        upperBound ^ 2 + f.diagonal.sum < f.coefficient * areaFloor :=
      of_decide_eq_true bill
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast,
      Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ) |>.mpr rational)
  have ub : r^2≤(upperBound:ℝ)^2:=pow_le_pow_left₀ L.covering.1 cap 2
  have positiveArea : 0≤(ownerFaceArea:ℝ):=by norm_num [ownerFaceArea]
  have b:=mul_le_mul_of_nonneg_left ub (show (0:ℝ)≤(pathCharge f.priced:ℝ)+(f.ownerCoefficient:ℝ)*39*(ownerFaceArea:ℝ) by positivity)
  have b₁:=mul_le_mul_of_nonneg_left o (show (0:ℝ)≤f.ownerCoefficient by positivity)
  have b₂:=mul_le_mul_of_nonneg_left area (show (0:ℝ)≤f.coefficient by positivity)
  nlinarith only [form,paths,paid,b,b₁,b₂]


theorem exclude_energy_general (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (f : PriceForm)
    (matrixOK : positive f=true) (bill : budget f=true) (paths : energy P.points f.priced≤(pathCharge f.priced:ℝ)*r^2) : False :=
  exclude_from_lower P L cap f (lower matrixOK P.points P.winds.unit_length) bill paths

theorem exclude_energy (P : Drawn T) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (f : PriceForm)
    (matrixOK : positive f=true) (bill : budget f=true) (paths : energy P.points f.priced≤(pathCharge f.priced:ℝ)*r^2) : False :=
  exclude_energy_general P.as_general L cap f matrixOK bill paths

theorem exclude (P : Drawn T) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (f : PriceForm) (codes : List Nat)
    (matrixOK : positive f=true) (bill : budget f=true) (legs : routes f (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.edges T.pattern (ear src) T.word) codes=true) : False :=
  exclude_energy P L cap f matrixOK bill (paths_pay P L.covering.1 legs)

def accepted (f : PriceForm) (k : Fin 471) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (w : List Int) (codes : List Nat) :=
  positive f && budget f && routes f (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.edges k e w) codes

theorem reject (P : Drawn T) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (f : PriceForm) (codes : List Nat) :
    accepted f T.pattern (ear src) T.word codes=false := by
  cases h : accepted f T.pattern (ear src) T.word codes with
  | false=>rfl
  | true=>
    simp only [accepted,Bool.and_eq_true] at h
    exact False.elim (exclude P L cap f codes h.1.1 h.1.2 h.2)

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual
