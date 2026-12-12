module

public import DiskCovering.N12.Lower.Energy.Certificates.Block000
public import DiskCovering.N12.Lower.Energy.Certificates.Block001
public import DiskCovering.N12.Lower.Energy.Certificates.Block002
public import DiskCovering.N12.Lower.Energy.Certificates.Block003
public import DiskCovering.N12.Lower.Energy.Certificates.Block004
public import DiskCovering.N12.Lower.Energy.Certificates.Block005
public import DiskCovering.N12.Lower.Energy.Certificates.Block006
public import DiskCovering.N12.Lower.Energy.Certificates.Block007
public import DiskCovering.N12.Lower.Energy.Certificates.Block008
public import DiskCovering.N12.Lower.Energy.Certificates.Block009
public import DiskCovering.N12.Lower.Energy.Certificates.Block010
public import DiskCovering.N12.Lower.Energy.Certificates.Block011
public import DiskCovering.N12.Lower.Energy.Certificates.Block012
public import DiskCovering.N12.Lower.Energy.Certificates.Block013
public import DiskCovering.N12.Lower.Energy.Certificates.Block014
public import DiskCovering.N12.Lower.Energy.Certificates.Block015
public import DiskCovering.N12.Lower.Energy.Certificates.Block016
public import DiskCovering.N12.Lower.Energy.Certificates.Block017
public import DiskCovering.N12.Lower.Energy.Certificates.Block018
public import DiskCovering.N12.Lower.Energy.Certificates.Block019
public import DiskCovering.N12.Lower.Energy.Certificates.Block020
public import DiskCovering.N12.Lower.Energy.Certificates.Block021
public import DiskCovering.N12.Lower.Energy.Certificates.Block022
public import DiskCovering.N12.Lower.Energy.Certificates.Block023
public import DiskCovering.N12.Lower.Energy.Certificates.Block024
public import DiskCovering.N12.Lower.Energy.Certificates.Block025

@[expose] public section

namespace DiskCovering.N12.Lower.Energy.Metric
open Certificates.Metric (metricCertificates metricCertificates0 metricCertificates0_checked metricCertificates1 metricCertificates10 metricCertificates10_checked metricCertificates11 metricCertificates11_checked metricCertificates12 metricCertificates12_checked metricCertificates13 metricCertificates13_checked metricCertificates14 metricCertificates14_checked metricCertificates15 metricCertificates15_checked metricCertificates16 metricCertificates16_checked metricCertificates17 metricCertificates17_checked metricCertificates18 metricCertificates18_checked metricCertificates19 metricCertificates19_checked metricCertificates1_checked metricCertificates2 metricCertificates20 metricCertificates20_checked metricCertificates21 metricCertificates21_checked metricCertificates22 metricCertificates22_checked metricCertificates23 metricCertificates23_checked metricCertificates24 metricCertificates24_checked metricCertificates25 metricCertificates25_checked metricCertificates2_checked metricCertificates3 metricCertificates3_checked metricCertificates4 metricCertificates4_checked metricCertificates5 metricCertificates5_checked metricCertificates6 metricCertificates6_checked metricCertificates7 metricCertificates7_checked metricCertificates8 metricCertificates8_checked metricCertificates9 metricCertificates9_checked)

theorem metricCertificates_checked : metricCertificates.all FarkasInput.check = true := by
  apply (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates)).mpr
  intro row member
  delta metricCertificates at member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates25)).mp metricCertificates25_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates24)).mp metricCertificates24_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates23)).mp metricCertificates23_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates22)).mp metricCertificates22_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates21)).mp metricCertificates21_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates20)).mp metricCertificates20_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates19)).mp metricCertificates19_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates18)).mp metricCertificates18_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates17)).mp metricCertificates17_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates16)).mp metricCertificates16_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates15)).mp metricCertificates15_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates14)).mp metricCertificates14_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates13)).mp metricCertificates13_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates12)).mp metricCertificates12_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates11)).mp metricCertificates11_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates10)).mp metricCertificates10_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates9)).mp metricCertificates9_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates8)).mp metricCertificates8_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates7)).mp metricCertificates7_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates6)).mp metricCertificates6_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates5)).mp metricCertificates5_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates4)).mp metricCertificates4_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates3)).mp metricCertificates3_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates2)).mp metricCertificates2_checked row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates1)).mp metricCertificates1_checked row h)
  intro member
  exact (List.all_eq_true (p := FarkasInput.check) (l := metricCertificates0)).mp metricCertificates0_checked row member

end DiskCovering.N12.Lower.Energy.Metric
