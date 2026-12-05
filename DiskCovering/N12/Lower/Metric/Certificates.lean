module

public import DiskCovering.N12.Lower.Metric.Certificates.Block000
public import DiskCovering.N12.Lower.Metric.Certificates.Block001
public import DiskCovering.N12.Lower.Metric.Certificates.Block002
public import DiskCovering.N12.Lower.Metric.Certificates.Block003
public import DiskCovering.N12.Lower.Metric.Certificates.Block004
public import DiskCovering.N12.Lower.Metric.Certificates.Block005
public import DiskCovering.N12.Lower.Metric.Certificates.Block006
public import DiskCovering.N12.Lower.Metric.Certificates.Block007
public import DiskCovering.N12.Lower.Metric.Certificates.Block008
public import DiskCovering.N12.Lower.Metric.Certificates.Block009
public import DiskCovering.N12.Lower.Metric.Certificates.Block010
public import DiskCovering.N12.Lower.Metric.Certificates.Block011
public import DiskCovering.N12.Lower.Metric.Certificates.Block012
public import DiskCovering.N12.Lower.Metric.Certificates.Block013
public import DiskCovering.N12.Lower.Metric.Certificates.Block014
public import DiskCovering.N12.Lower.Metric.Certificates.Block015
public import DiskCovering.N12.Lower.Metric.Certificates.Block016
public import DiskCovering.N12.Lower.Metric.Certificates.Block017
public import DiskCovering.N12.Lower.Metric.Certificates.Block018
public import DiskCovering.N12.Lower.Metric.Certificates.Block019
public import DiskCovering.N12.Lower.Metric.Certificates.Block020
public import DiskCovering.N12.Lower.Metric.Certificates.Block021
public import DiskCovering.N12.Lower.Metric.Certificates.Block022
public import DiskCovering.N12.Lower.Metric.Certificates.Block023
public import DiskCovering.N12.Lower.Metric.Certificates.Block024
public import DiskCovering.N12.Lower.Metric.Certificates.Block025

@[expose] public section

namespace DiskCovering.N12.Metric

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

end DiskCovering.N12.Metric
