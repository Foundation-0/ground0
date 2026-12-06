/-
SPDX-License-Identifier: Apache-2.0
PC-WSC-Seq: Standalone Pure-Init Lean 4.36.0 Concrete Depth-L Certificate
Emitted deterministically from live HuggingFaceTB/SmolLM2-360M depth-24 measurements.
Source results payload_sha256: c312b8d0afde58eff1f24a3300d0c4ba7565b39f9a44f345e74bef848161c663
Zero Mathlib, zero sorry/admit/axiom, literal [] axioms on every public theorem,
verified via `leanchecker --fresh` (RC=0).
-/

namespace SmolLM2SeqDepthCert

/-! ## Constructive Axiom-Free Reflection & Telescopic Depth-L Kernel -/

theorem nat_ble_true_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le b
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact Nat.succ_le_succ (ih h)

theorem nat_le_ble_true {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact ih (Nat.le_of_succ_le_succ h)

def ceilDiv (num den : Nat) : Nat := (num + den - 1) / den

def stepBound (scale lam prev eps : Nat) : Nat :=
  ceilDiv (lam * prev) scale + eps

def telescopicBoundsLoop (scale cur : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (lam, eps) :: rest =>
      let nxt := stepBound scale lam cur eps
      nxt :: telescopicBoundsLoop scale nxt rest

def telescopicBounds (scale : Nat) (layers : List (Nat × Nat)) : List Nat :=
  telescopicBoundsLoop scale 0 layers

def allLeBool (xs ys : List Nat) : Bool :=
  match xs with
  | [] =>
      match ys with
      | [] => true
      | _ :: _ => false
  | a :: as =>
      match ys with
      | [] => false
      | b :: bs =>
          match Nat.ble a b with
          | true => allLeBool as bs
          | false => false

inductive AllLe : List Nat → List Nat → Prop where
  | nil : AllLe [] []
  | cons {a b : Nat} {as bs : List Nat} : a ≤ b → AllLe as bs → AllLe (a :: as) (b :: bs)

theorem allLeBool_sound (xs ys : List Nat) (h : allLeBool xs ys = true) : AllLe xs ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact AllLe.nil
      | cons _ _ => cases h
  | cons a as ih =>
      cases ys with
      | nil => cases h
      | cons b bs =>
          cases hble : Nat.ble a b with
          | false =>
              rw [allLeBool, hble] at h
              cases h
          | true =>
              rw [allLeBool, hble] at h
              exact AllLe.cons (nat_ble_true_le hble) (ih bs h)

theorem allLeBool_complete (xs ys : List Nat) (h : AllLe xs ys) : allLeBool xs ys = true := by
  induction h with
  | nil => rfl
  | @cons a b as bs hab _ ih =>
      have hble : Nat.ble a b = true := nat_le_ble_true hab
      rw [allLeBool, hble]
      exact ih

theorem allLeBool_false_not_allLe (xs ys : List Nat) (h : allLeBool xs ys = false) : ¬ AllLe xs ys := by
  intro hall
  have ht : allLeBool xs ys = true := allLeBool_complete xs ys hall
  rw [h] at ht
  cases ht

def listLastOrZero : List Nat → Nat
  | [] => 0
  | x :: rest =>
      match rest with
      | [] => x
      | y :: ys => listLastOrZero (y :: ys)

theorem allLe_last_le (xs ys : List Nat) (h : AllLe xs ys) : listLastOrZero xs ≤ listLastOrZero ys := by
  induction xs generalizing ys with
  | nil =>
      cases h with
      | nil => exact Nat.le_refl 0
  | cons a as ih =>
      cases h with
      | @cons _ b _ bs hab htail =>
          cases as with
          | nil =>
              cases htail with
              | nil => exact hab
          | cons a2 as2 =>
              cases bs with
              | nil => cases htail
              | cons b2 bs2 => exact ih (b2 :: bs2) htail

/-! ## Live Measured HuggingFaceTB/SmolLM2-360M Depth-L Concrete Parameters -/

def layerTotalBits (m k tBits scaleBits initBits sideBits : Nat) : Nat :=
  m * (initBits + tBits * (k / 2 - 1) + scaleBits + sideBits)

def cascadeTotalBits (nLayers mO kO mD kD tBits scaleBits initBits sideBits : Nat) : Nat :=
  nLayers * (layerTotalBits mO kO tBits scaleBits initBits sideBits
             + layerTotalBits mD kD tBits scaleBits initBits sideBits)

def certDepthL : Nat := 24
def certTBits : Nat := 6
def certScaleDenom : Nat := 10000
def metricScale : Nat := 1000000
def aprioriBudgetRmsScaled : Nat := 1305680
def s1TotalBits : Nat := 244039680
def s2TotalBits : Nat := 244500480
def s3TotalBits : Nat := 244500480
def s2ComputedBits : Nat := cascadeTotalBits certDepthL 960 960 960 2560 certTBits 16 16 0
def s3ComputedBits : Nat := cascadeTotalBits certDepthL 960 960 960 2560 certTBits 16 16 0
def s0IdPplScaled : Nat := 42873683
def s1IdPplScaled : Nat := 841559098083
def s2IdPplScaled : Nat := 87401480
def s3IdPplScaled : Nat := 88381640
def s3OverfitIdPplScaled : Nat := 8449257325
def s2OodPplScaled : Nat := 25255181
def s3OodPplScaled : Nat := 39688560
def s3OverfitOodPplScaled : Nat := 13054368673
def s2FinalIdRelDriftScaled : Nat := 318666
def s3FinalIdRelDriftScaled : Nat := 316805
def s2IdKlScaled : Nat := 619653
def s3IdKlScaled : Nat := 652568
def s3MedianSlackNum : Nat := 811100889
def s3MedianSlackDen : Nat := 1531769470
def s2MedianSlackNum : Nat := 4575800135749
def s2MedianSlackDen : Nat := 294869303588

def s3LayerParams : List (Nat × Nat) := [(10000, 3313), (7081, 1506), (7305, 1514), (175908, 63883), (10379, 1172), (10544, 1186), (10475, 1328), (10401, 1591), (10339, 1784), (10440, 1918), (10237, 2027), (10148, 2121), (10356, 2036), (11098, 5946), (11508, 1876), (11771, 1908), (11872, 1926), (11916, 1916), (11941, 2058), (11953, 1885), (11971, 1945), (11988, 2354), (12003, 3690), (11975, 4520)]
def s3CalRmsScaled : List Nat := [3017, 2217, 2002, 65670, 62901, 61047, 58618, 55627, 52093, 48872, 44472, 39419, 34774, 33222, 32097, 31645, 31420, 31278, 31168, 31057, 30969, 30915, 30980, 31079]
def s3EmpiricalRmsScaled : List Nat := [6507, 8010, 9617, 391314, 390496, 390302, 390060, 389785, 389507, 389767, 389464, 389235, 389598, 392912, 392340, 392537, 392563, 392822, 393274, 393876, 394478, 394721, 397082, 398394]
def s3EmpiricalOodRmsScaled : List Nat := [9003, 10005, 11549, 372695, 372340, 372224, 372134, 372027, 371905, 371918, 371845, 372002, 372721, 385791, 385886, 385823, 385891, 385722, 385774, 386028, 386067, 386825, 388706, 390558]
def s3ComputedBounds : List Nat := telescopicBounds certScaleDenom s3LayerParams

def s2LayerParams : List (Nat × Nat) := [(10000, 5835), (12014, 1549), (11988, 1720), (391366, 64404), (13253, 1672), (13253, 1781), (13252, 1903), (13252, 2317), (13251, 2604), (13251, 2559), (13249, 2645), (13252, 2874), (13250, 2898), (13465, 7097), (13267, 2635), (13263, 2650), (13264, 2525), (13264, 2573), (13264, 2865), (13265, 2650), (13264, 2813), (13266, 3303), (13264, 4716), (13274, 5644)]
def s2CalRmsScaled : List Nat := [5279, 5862, 6581, 205303, 205321, 205350, 205371, 205404, 205438, 205408, 205399, 205436, 205442, 208853, 208883, 208838, 208847, 208836, 208807, 208855, 208891, 209015, 209078, 209576]
def s2EmpiricalRmsScaled : List Nat := [6719, 8039, 9474, 382539, 382404, 382445, 382490, 382381, 382493, 382792, 383097, 383494, 384451, 396815, 396895, 397138, 397034, 397117, 397379, 397489, 397616, 397851, 399781, 400734]
def s2EmpiricalOodRmsScaled : List Nat := [8843, 9717, 11026, 417213, 416750, 416818, 416902, 416858, 416970, 417645, 417925, 418278, 419557, 433515, 433443, 433761, 433745, 433898, 434123, 434544, 434905, 435473, 437717, 439071]
def s2ComputedBounds : List Nat := telescopicBounds certScaleDenom s2LayerParams

def s1LayerParams : List (Nat × Nat) := [(10000, 12838), (15404, 8157), (12171, 6103), (319220, 778090), (10337, 6101), (10314, 7084), (10327, 6982), (10322, 7983), (10336, 8283), (10316, 9151), (10329, 8006), (10261, 12506), (10332, 57879), (41750, 3771338), (11323, 15077), (11309, 15109), (11333, 13847), (11305, 18505), (11290, 21176), (11307, 15122), (11337, 15434), (11315, 15555), (11269, 17464), (11353, 16843)]
def s1CalRmsScaled : List Nat := [12259, 17349, 19912, 1100034, 1100850, 1099606, 1099122, 1098215, 1098810, 1096839, 1096753, 1092379, 1097676, 1478058, 1480585, 1479793, 1482398, 1481985, 1478808, 1477602, 1480716, 1480796, 1475345, 1479512]
def s1EmpiricalRmsScaled : List Nat := [11702, 15784, 18578, 1058673, 1058854, 1057706, 1057328, 1056848, 1058121, 1057345, 1058280, 1055922, 1062884, 1327689, 1329756, 1328580, 1330538, 1329464, 1326648, 1324659, 1328041, 1328138, 1324443, 1329325]
def s1ComputedBounds : List Nat := telescopicBounds certScaleDenom s1LayerParams

def s3OverfitLayerParams : List (Nat × Nat) := [(10000, 2865), (7364, 1824), (13441, 1370), (275950, 28174), (6677, 7964), (5931, 899), (15127, 1182), (18942, 1467), (9073, 1202), (21922, 2219), (14540, 1829), (9343, 1280), (15384, 1798), (13497, 5638), (2114, 1573), (13346, 1655), (7663, 1143), (20317, 2095), (11685, 1333), (12775, 1721), (7255, 1451), (10383, 1886), (15780, 3243), (8358, 2708)]
def s3OverfitCalRmsScaled : List Nat := [2240, 542, 910, 11529, 1102, 602, 678, 694, 895, 947, 956, 932, 1054, 5211, 1003, 887, 929, 903, 777, 1061, 1113, 1480, 2133, 2057]
def s3OverfitEmpiricalRmsScaled : List Nat := [10469, 12225, 13889, 755805, 757558, 758239, 758238, 758099, 758253, 758590, 759086, 759729, 761261, 782427, 782590, 782816, 782697, 782875, 783150, 783207, 783395, 783744, 786446, 788665]
def s3OverfitComputedBounds : List Nat := telescopicBounds certScaleDenom s3OverfitLayerParams

/-! ## Machine-Checked Concrete A-Priori Depth-L Certificates (Literal [] Axioms) -/

theorem smollm2_s3_depth_exact : s3EmpiricalRmsScaled.length = certDepthL := rfl

theorem smollm2_s2_depth_exact : s2EmpiricalRmsScaled.length = certDepthL := rfl

theorem smollm2_s2_computed_bits_match : s2ComputedBits = s2TotalBits := rfl

theorem smollm2_s3_computed_bits_match : s3ComputedBits = s3TotalBits := rfl

theorem smollm2_s2_s3_exact_bit_parity : s2ComputedBits = s3ComputedBits := rfl

theorem smollm2_s1_within_bit_budget : s1TotalBits ≤ s2TotalBits :=
  nat_ble_true_le rfl

theorem smollm2_s3_cal_all_layers_apriori_cert : AllLe s3CalRmsScaled s3ComputedBounds :=
  allLeBool_sound s3CalRmsScaled s3ComputedBounds rfl

theorem smollm2_s2_cal_all_layers_apriori_cert : AllLe s2CalRmsScaled s2ComputedBounds :=
  allLeBool_sound s2CalRmsScaled s2ComputedBounds rfl

theorem smollm2_s3_eval_id_breaks_apriori_cert : ¬ AllLe s3EmpiricalRmsScaled s3ComputedBounds :=
  allLeBool_false_not_allLe s3EmpiricalRmsScaled s3ComputedBounds rfl

theorem smollm2_s2_eval_id_breaks_apriori_cert : ¬ AllLe s2EmpiricalRmsScaled s2ComputedBounds :=
  allLeBool_false_not_allLe s2EmpiricalRmsScaled s2ComputedBounds rfl

theorem smollm2_s3_ood_breaks_apriori_cert : ¬ AllLe s3EmpiricalOodRmsScaled s3ComputedBounds :=
  allLeBool_false_not_allLe s3EmpiricalOodRmsScaled s3ComputedBounds rfl

theorem smollm2_s3_final_layer_telescopic_bound :
    listLastOrZero s3EmpiricalRmsScaled ≤ listLastOrZero s3ComputedBounds :=
  nat_ble_true_le rfl

theorem smollm2_s2_final_layer_telescopic_bound :
    listLastOrZero s2EmpiricalRmsScaled ≤ listLastOrZero s2ComputedBounds :=
  nat_ble_true_le rfl

theorem smollm2_s3_apriori_bound_exceeds_budget : aprioriBudgetRmsScaled + 1 ≤ listLastOrZero s3ComputedBounds :=
  nat_ble_true_le rfl

theorem smollm2_r5_neg_ctrl_s1_rejected_bound_exceeds_budget : aprioriBudgetRmsScaled + 1 ≤ listLastOrZero s1ComputedBounds :=
  nat_ble_true_le rfl

theorem smollm2_r5_neg_ctrl_s3_overfit_rejected_breaks_apriori_cert : ¬ AllLe s3OverfitEmpiricalRmsScaled s3OverfitComputedBounds :=
  allLeBool_false_not_allLe s3OverfitEmpiricalRmsScaled s3OverfitComputedBounds rfl

theorem smollm2_s3_median_slack_within_3x : s3MedianSlackNum ≤ 3 * s3MedianSlackDen :=
  nat_ble_true_le rfl

theorem smollm2_s3_strictly_beats_s2_id_drift : s3FinalIdRelDriftScaled + 1 ≤ s2FinalIdRelDriftScaled :=
  nat_ble_true_le rfl

theorem smollm2_s3_overfit_or_tie_id_ppl : s2IdPplScaled ≤ s3IdPplScaled :=
  nat_ble_true_le rfl

theorem smollm2_s3_not_better_than_s2_id_kl : s2IdKlScaled ≤ s3IdKlScaled :=
  nat_ble_true_le rfl

theorem smollm2_s3_ood_overfit_obstruction_witness : s2OodPplScaled ≤ s3OodPplScaled :=
  nat_ble_true_le rfl

theorem smollm2_overfit_probe_worsens_id_ppl : s2IdPplScaled + 1 ≤ s3OverfitIdPplScaled :=
  nat_ble_true_le rfl

theorem smollm2_overfit_probe_worsens_ood_ppl : s2OodPplScaled + 1 ≤ s3OverfitOodPplScaled :=
  nat_ble_true_le rfl

end SmolLM2SeqDepthCert
