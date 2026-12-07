/-
SPDX-License-Identifier: Apache-2.0
(V1.1 A-Priori Cal-Only): Emitted Real-Model Proof-Carrying Certificate.
Auto-generated deterministically from verified SmolLM2-360M layer telemetry with strictly
a-priori cal-only BandCert bounds (zero X_eval peeking).
100% Standalone Pure-Init Lean 4.36.0 (0 Mathlib, 0 sorry/admit/axiom,
literal [] axioms on every public theorem, verified via `leanchecker --fresh`).
-/

namespace PCWSCEmittedCert

theorem nat_ble_true_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le b
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact Nat.succ_le_succ (ih h)

theorem nat_beq_true_eq {a b : Nat} (h : Nat.beq a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => rfl
      | succ _ => cases h
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact congrArg Nat.succ (ih h)

theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => cases h

theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => cases h

structure BandCert where
  lamBarNum : Nat
  editEnergyNum : Nat
  quantEnergyNum : Nat
  youngP : Nat
  youngQ : Nat
  bandBoundNum : Nat

structure LayerCert where
  layerId : Nat
  mRows : Nat
  kCols : Nat
  bBits : Nat
  scaleBits : Nat
  extraBits : Nat
  nominalRowBits : Nat
  maxBiasedWeight : Nat
  empDriftNum : Nat
  empDriftDen : Nat
  certBoundNum : Nat
  certBoundDen : Nat
  slackCapNum : Nat
  slackCapDen : Nat
  bandCerts : List BandCert

def bandYoungUpper (b : BandCert) : Nat :=
  if Nat.beq b.editEnergyNum 0 then
    b.lamBarNum * b.quantEnergyNum
  else
    b.lamBarNum * (b.youngQ * (b.youngP + b.youngQ) * b.editEnergyNum +
                   b.youngP * (b.youngP + b.youngQ) * b.quantEnergyNum)

def bandYoungDen (b : BandCert) : Nat :=
  if Nat.beq b.editEnergyNum 0 then 1 else b.youngP * b.youngQ

def bandBoundValid (b : BandCert) : Prop :=
  0 < bandYoungDen b ∧ bandYoungUpper b ≤ b.bandBoundNum * bandYoungDen b

def allBandsValid (bs : List BandCert) : Prop :=
  match bs with
  | [] => True
  | b :: rest => bandBoundValid b ∧ allBandsValid rest

def sumBandBounds (bs : List BandCert) : Nat :=
  match bs with
  | [] => 0
  | b :: rest => b.bandBoundNum + sumBandBounds rest

def bitBudgetValid (c : LayerCert) : Prop :=
  c.extraBits = 0 ∧ c.kCols * c.bBits + c.scaleBits ≤ c.nominalRowBits

def bf16HeadroomValid (c : LayerCert) : Prop :=
  c.maxBiasedWeight ≤ 128

def driftCertified (c : LayerCert) : Prop :=
  0 < c.empDriftDen ∧ 0 < c.certBoundDen ∧
  c.empDriftNum * c.certBoundDen ≤ c.certBoundNum * c.empDriftDen

def slackNonVacuous (c : LayerCert) : Prop :=
  0 < c.empDriftNum ∧ 0 < c.slackCapDen ∧
  c.certBoundNum * c.empDriftDen * c.slackCapDen ≤
    c.slackCapNum * c.empDriftNum * c.certBoundDen

def nonEmptyBands (bs : List BandCert) : Prop :=
  match bs with
  | [] => False
  | _ :: _ => True

def bandsAggregateValid (c : LayerCert) : Prop :=
  nonEmptyBands c.bandCerts ∧ allBandsValid c.bandCerts ∧ sumBandBounds c.bandCerts ≤ c.certBoundNum

def pcwsc_layer_cert_valid (c : LayerCert) : Prop :=
  bitBudgetValid c ∧
  bf16HeadroomValid c ∧
  bandsAggregateValid c ∧
  driftCertified c ∧
  slackNonVacuous c

def bandBoundCheck (b : BandCert) : Bool :=
  Nat.ble 1 (bandYoungDen b) && Nat.ble (bandYoungUpper b) (b.bandBoundNum * bandYoungDen b)

def allBandsCheck (bs : List BandCert) : Bool :=
  match bs with
  | [] => true
  | b :: rest => bandBoundCheck b && allBandsCheck rest

def nonEmptyBandsCheck (bs : List BandCert) : Bool :=
  match bs with
  | [] => false
  | _ :: _ => true

def layerCertCheck (c : LayerCert) : Bool :=
  Nat.beq c.extraBits 0 &&
  Nat.ble (c.kCols * c.bBits + c.scaleBits) c.nominalRowBits &&
  Nat.ble c.maxBiasedWeight 128 &&
  nonEmptyBandsCheck c.bandCerts &&
  allBandsCheck c.bandCerts &&
  Nat.ble (sumBandBounds c.bandCerts) c.certBoundNum &&
  Nat.ble 1 c.empDriftDen &&
  Nat.ble 1 c.certBoundDen &&
  Nat.ble (c.empDriftNum * c.certBoundDen) (c.certBoundNum * c.empDriftDen) &&
  Nat.ble 1 c.empDriftNum &&
  Nat.ble 1 c.slackCapDen &&
  Nat.ble (c.certBoundNum * c.empDriftDen * c.slackCapDen)
          (c.slackCapNum * c.empDriftNum * c.certBoundDen)

theorem nonEmptyBandsCheck_sound {bs : List BandCert} (h : nonEmptyBandsCheck bs = true) :
    nonEmptyBands bs := by
  cases bs with
  | nil => cases h
  | cons _ _ => exact True.intro

theorem bandBoundCheck_sound {b : BandCert} (h : bandBoundCheck b = true) : bandBoundValid b := by
  unfold bandBoundCheck at h
  exact ⟨nat_ble_true_le (bool_and_left h), nat_ble_true_le (bool_and_right h)⟩

theorem allBandsCheck_sound {bs : List BandCert} (h : allBandsCheck bs = true) : allBandsValid bs := by
  induction bs with
  | nil => exact True.intro
  | cons b rest ih =>
      unfold allBandsCheck at h
      exact ⟨bandBoundCheck_sound (bool_and_left h), ih (bool_and_right h)⟩

theorem layerCertCheck_sound {c : LayerCert} (h : layerCertCheck c = true) :
    pcwsc_layer_cert_valid c := by
  unfold layerCertCheck at h
  have h12 := bool_and_right h
  have h11r := bool_and_left h
  have h11 := bool_and_right h11r
  have h10r := bool_and_left h11r
  have h10 := bool_and_right h10r
  have h9r := bool_and_left h10r
  have h9 := bool_and_right h9r
  have h8r := bool_and_left h9r
  have h8 := bool_and_right h8r
  have h7r := bool_and_left h8r
  have h7 := bool_and_right h7r
  have h6r := bool_and_left h7r
  have h6 := bool_and_right h6r
  have h5r := bool_and_left h6r
  have h5 := bool_and_right h5r
  have h4r := bool_and_left h5r
  have h4 := bool_and_right h4r
  have h3r := bool_and_left h4r
  have h3 := bool_and_right h3r
  have h2r := bool_and_left h3r
  have h2 := bool_and_right h2r
  have h1 := bool_and_left h2r
  refine ⟨⟨nat_beq_true_eq h1, nat_ble_true_le h2⟩,
          nat_ble_true_le h3,
          ⟨nonEmptyBandsCheck_sound h4, allBandsCheck_sound h5, nat_ble_true_le h6⟩,
          ⟨nat_ble_true_le h7, nat_ble_true_le h8, nat_ble_true_le h9⟩,
          ⟨nat_ble_true_le h10, nat_ble_true_le h11, nat_ble_true_le h12⟩⟩

def allLayersValid (cs : List LayerCert) : Prop :=
  match cs with
  | [] => True
  | c :: rest => pcwsc_layer_cert_valid c ∧ allLayersValid rest

def allLayersCheck (cs : List LayerCert) : Bool :=
  match cs with
  | [] => true
  | c :: rest => layerCertCheck c && allLayersCheck rest

theorem allLayersCheck_sound {cs : List LayerCert} (h : allLayersCheck cs = true) :
    allLayersValid cs := by
  induction cs with
  | nil => exact True.intro
  | cons c rest ih =>
      unfold allLayersCheck at h
      exact ⟨layerCertCheck_sound (bool_and_left h), ih (bool_and_right h)⟩

def cert_L3_self_attn_v_proj_2bit : LayerCert :=
  { layerId := 32
    mRows := 320
    kCols := 960
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 1936
    maxBiasedWeight := 109
    empDriftNum := 771071
    empDriftDen := 100000
    certBoundNum := 11056482539
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 18622, editEnergyNum := 1, quantEnergyNum := 2353, youngP := 1, youngQ := 16, bandBoundNum := 46872738 },
      { lamBarNum := 1795, editEnergyNum := 1, quantEnergyNum := 38641, youngP := 1, youngQ := 16, bandBoundNum := 73726148 },
      { lamBarNum := 425, editEnergyNum := 1, quantEnergyNum := 756728, youngP := 1, youngQ := 16, bandBoundNum := 341717213 },
      { lamBarNum := 154, editEnergyNum := 1, quantEnergyNum := 12936989, youngP := 1, youngQ := 16, bandBoundNum := 2116817444 },
      { lamBarNum := 35, editEnergyNum := 28345, quantEnergyNum := 34278061, youngP := 1, youngQ := 16, bandBoundNum := 1291580669 },
      { lamBarNum := 8, editEnergyNum := 148806, quantEnergyNum := 843003613, youngP := 1, youngQ := 16, bandBoundNum := 7185768327 }
    ] }

theorem smollm2_L3_self_attn_v_proj_2bit_valid : pcwsc_layer_cert_valid cert_L3_self_attn_v_proj_2bit :=
  layerCertCheck_sound rfl

def cert_L7_self_attn_o_proj_2bit : LayerCert :=
  { layerId := 72
    mRows := 960
    kCols := 960
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 1936
    maxBiasedWeight := 109
    empDriftNum := 6506402
    empDriftDen := 100000
    certBoundNum := 82170989807
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 59218, editEnergyNum := 1, quantEnergyNum := 32737, youngP := 1, youngQ := 16, bandBoundNum := 2060790102 },
      { lamBarNum := 12625, editEnergyNum := 1, quantEnergyNum := 471611, youngP := 1, youngQ := 16, bandBoundNum := 6326434055 },
      { lamBarNum := 2763, editEnergyNum := 1, quantEnergyNum := 2234426, youngP := 1, youngQ := 16, bandBoundNum := 6559623449 },
      { lamBarNum := 619, editEnergyNum := 1, quantEnergyNum := 9828462, youngP := 1, youngQ := 16, bandBoundNum := 6464067125 },
      { lamBarNum := 139, editEnergyNum := 292985, quantEnergyNum := 27034809, youngP := 1, youngQ := 8, bandBoundNum := 4594092493 },
      { lamBarNum := 81, editEnergyNum := 1635307, quantEnergyNum := 626453622, youngP := 1, youngQ := 16, bandBoundNum := 56165982583 }
    ] }

theorem smollm2_L7_self_attn_o_proj_2bit_valid : pcwsc_layer_cert_valid cert_L7_self_attn_o_proj_2bit :=
  layerCertCheck_sound rfl

def cert_L11_self_attn_k_proj_2bit : LayerCert :=
  { layerId := 112
    mRows := 320
    kCols := 960
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 1936
    maxBiasedWeight := 109
    empDriftNum := 4274799
    empDriftDen := 100000
    certBoundNum := 60810953868
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 30413, editEnergyNum := 1, quantEnergyNum := 7297, youngP := 1, youngQ := 16, bandBoundNum := 236310911 },
      { lamBarNum := 4508, editEnergyNum := 1, quantEnergyNum := 108563, youngP := 1, youngQ := 16, bandBoundNum := 520066266 },
      { lamBarNum := 750, editEnergyNum := 1, quantEnergyNum := 4413843, youngP := 1, youngQ := 16, bandBoundNum := 3517293891 },
      { lamBarNum := 239, editEnergyNum := 1, quantEnergyNum := 38676052, youngP := 1, youngQ := 16, bandBoundNum := 9821304018 },
      { lamBarNum := 48, editEnergyNum := 131768, quantEnergyNum := 124045661, youngP := 1, youngQ := 16, bandBoundNum := 6433851399 },
      { lamBarNum := 14, editEnergyNum := 964867, quantEnergyNum := 2692604305, youngP := 1, youngQ := 16, bandBoundNum := 40282127383 }
    ] }

theorem smollm2_L11_self_attn_k_proj_2bit_valid : pcwsc_layer_cert_valid cert_L11_self_attn_k_proj_2bit :=
  layerCertCheck_sound rfl

def cert_L15_mlp_down_proj_2bit : LayerCert :=
  { layerId := 152
    mRows := 960
    kCols := 2560
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 5136
    maxBiasedWeight := 109
    empDriftNum := 2908900
    empDriftDen := 10000
    certBoundNum := 69742234029
    certBoundDen := 100000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 45964, editEnergyNum := 1, quantEnergyNum := 2837, youngP := 1, youngQ := 16, bandBoundNum := 139331248 },
      { lamBarNum := 16118, editEnergyNum := 1, quantEnergyNum := 61292, youngP := 1, youngQ := 16, bandBoundNum := 1049922491 },
      { lamBarNum := 6097, editEnergyNum := 1, quantEnergyNum := 239139, youngP := 1, youngQ := 16, bandBoundNum := 1549261038 },
      { lamBarNum := 2353, editEnergyNum := 1, quantEnergyNum := 693106, youngP := 1, youngQ := 16, bandBoundNum := 1732848321 },
      { lamBarNum := 858, editEnergyNum := 1, quantEnergyNum := 787991, youngP := 1, youngQ := 16, bandBoundNum := 718366882 },
      { lamBarNum := 318, editEnergyNum := 807196, quantEnergyNum := 178139260, youngP := 1, youngQ := 16, bandBoundNum := 64552504049 }
    ] }

theorem smollm2_L15_mlp_down_proj_2bit_valid : pcwsc_layer_cert_valid cert_L15_mlp_down_proj_2bit :=
  layerCertCheck_sound rfl

def cert_L19_self_attn_v_proj_2bit : LayerCert :=
  { layerId := 192
    mRows := 320
    kCols := 960
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 1936
    maxBiasedWeight := 109
    empDriftNum := 1579965
    empDriftDen := 100000
    certBoundNum := 26419564575
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 27303, editEnergyNum := 1, quantEnergyNum := 8746, youngP := 1, youngQ := 16, bandBoundNum := 254180692 },
      { lamBarNum := 4710, editEnergyNum := 1, quantEnergyNum := 178780, youngP := 1, youngQ := 16, bandBoundNum := 894762233 },
      { lamBarNum := 639, editEnergyNum := 1, quantEnergyNum := 1894036, youngP := 1, youngQ := 16, bandBoundNum := 1285942930 },
      { lamBarNum := 175, editEnergyNum := 1, quantEnergyNum := 24310520, youngP := 1, youngQ := 16, bandBoundNum := 4520240288 },
      { lamBarNum := 33, editEnergyNum := 89178, quantEnergyNum := 108457367, youngP := 1, youngQ := 16, bandBoundNum := 3852815289 },
      { lamBarNum := 7, editEnergyNum := 639532, quantEnergyNum := 2088809255, youngP := 1, youngQ := 16, bandBoundNum := 15611623143 }
    ] }

theorem smollm2_L19_self_attn_v_proj_2bit_valid : pcwsc_layer_cert_valid cert_L19_self_attn_v_proj_2bit :=
  layerCertCheck_sound rfl

def cert_L23_self_attn_q_proj_2bit : LayerCert :=
  { layerId := 232
    mRows := 960
    kCols := 960
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 1936
    maxBiasedWeight := 109
    empDriftNum := 956905
    empDriftDen := 10000
    certBoundNum := 13869046510
    certBoundDen := 100000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 29144, editEnergyNum := 1, quantEnergyNum := 1329, youngP := 1, youngQ := 16, bandBoundNum := 41648598 },
      { lamBarNum := 4568, editEnergyNum := 1, quantEnergyNum := 40147, youngP := 1, youngQ := 16, bandBoundNum := 194931121 },
      { lamBarNum := 1172, editEnergyNum := 1, quantEnergyNum := 1168991, youngP := 1, youngQ := 16, bandBoundNum := 1455705967 },
      { lamBarNum := 241, editEnergyNum := 1, quantEnergyNum := 7884481, youngP := 1, youngQ := 16, bandBoundNum := 2018924014 },
      { lamBarNum := 50, editEnergyNum := 84223, quantEnergyNum := 27496814, youngP := 1, youngQ := 16, bandBoundNum := 1532357794 },
      { lamBarNum := 13, editEnergyNum := 415707, quantEnergyNum := 617817757, youngP := 1, youngQ := 16, bandBoundNum := 8625479016 }
    ] }

theorem smollm2_L23_self_attn_q_proj_2bit_valid : pcwsc_layer_cert_valid cert_L23_self_attn_q_proj_2bit :=
  layerCertCheck_sound rfl

def cert_L27_self_attn_k_proj_2bit : LayerCert :=
  { layerId := 272
    mRows := 320
    kCols := 960
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 1936
    maxBiasedWeight := 109
    empDriftNum := 4655793
    empDriftDen := 100000
    certBoundNum := 59995960104
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 26901, editEnergyNum := 1, quantEnergyNum := 5937, youngP := 1, youngQ := 16, bandBoundNum := 170150507 },
      { lamBarNum := 4323, editEnergyNum := 1, quantEnergyNum := 386757, youngP := 1, youngQ := 16, bandBoundNum := 1776520909 },
      { lamBarNum := 1146, editEnergyNum := 1, quantEnergyNum := 7181284, youngP := 1, youngQ := 16, bandBoundNum := 8744130413 },
      { lamBarNum := 267, editEnergyNum := 1, quantEnergyNum := 27326291, youngP := 1, youngQ := 16, bandBoundNum := 7752131718 },
      { lamBarNum := 59, editEnergyNum := 197794, quantEnergyNum := 60776775, youngP := 1, youngQ := 16, bandBoundNum := 4008331465 },
      { lamBarNum := 24, editEnergyNum := 1047814, quantEnergyNum := 1455575960, youngP := 1, youngQ := 16, bandBoundNum := 37544695092 }
    ] }

theorem smollm2_L27_self_attn_k_proj_2bit_valid : pcwsc_layer_cert_valid cert_L27_self_attn_k_proj_2bit :=
  layerCertCheck_sound rfl

def cert_L30_self_attn_o_proj_2bit : LayerCert :=
  { layerId := 302
    mRows := 960
    kCols := 960
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 1936
    maxBiasedWeight := 109
    empDriftNum := 2837428
    empDriftDen := 1000
    certBoundNum := 35108873290
    certBoundDen := 10000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 10070, editEnergyNum := 1, quantEnergyNum := 3523, youngP := 1, youngQ := 16, bandBoundNum := 37865089 },
      { lamBarNum := 2156, editEnergyNum := 1, quantEnergyNum := 528569, youngP := 1, youngQ := 16, bandBoundNum := 1210856089 },
      { lamBarNum := 474, editEnergyNum := 1, quantEnergyNum := 3394993, youngP := 1, youngQ := 16, bandBoundNum := 1709811408 },
      { lamBarNum := 130, editEnergyNum := 1, quantEnergyNum := 17957415, youngP := 1, youngQ := 16, bandBoundNum := 2480370157 },
      { lamBarNum := 31, editEnergyNum := 414336, quantEnergyNum := 45702928, youngP := 1, youngQ := 12, bandBoundNum := 1701834074 },
      { lamBarNum := 22, editEnergyNum := 1261423, quantEnergyNum := 1176315049, youngP := 1, youngQ := 16, bandBoundNum := 27968136473 }
    ] }

theorem smollm2_L30_self_attn_o_proj_2bit_valid : pcwsc_layer_cert_valid cert_L30_self_attn_o_proj_2bit :=
  layerCertCheck_sound rfl

def cert_L3_self_attn_v_proj_3bit : LayerCert :=
  { layerId := 33
    mRows := 320
    kCols := 960
    bBits := 3
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 2896
    maxBiasedWeight := 109
    empDriftNum := 2315648
    empDriftDen := 1000000
    certBoundNum := 31724160142
    certBoundDen := 10000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 18622, editEnergyNum := 1, quantEnergyNum := 3970, youngP := 1, youngQ := 16, bandBoundNum := 78866498 },
      { lamBarNum := 1795, editEnergyNum := 1, quantEnergyNum := 59286, youngP := 1, youngQ := 16, bandBoundNum := 113100034 },
      { lamBarNum := 425, editEnergyNum := 1, quantEnergyNum := 1516975, youngP := 1, youngQ := 16, bandBoundNum := 685016249 },
      { lamBarNum := 154, editEnergyNum := 1, quantEnergyNum := 29263974, youngP := 1, youngQ := 16, bandBoundNum := 4788320364 },
      { lamBarNum := 35, editEnergyNum := 283449, quantEnergyNum := 84792736, youngP := 1, youngQ := 16, bandBoundNum := 3321882025 },
      { lamBarNum := 8, editEnergyNum := 1488053, quantEnergyNum := 2651129384, youngP := 1, youngQ := 16, bandBoundNum := 22736974972 }
    ] }

theorem smollm2_L3_self_attn_v_proj_3bit_valid : pcwsc_layer_cert_valid cert_L3_self_attn_v_proj_3bit :=
  layerCertCheck_sound rfl

def cert_L7_self_attn_o_proj_3bit : LayerCert :=
  { layerId := 73
    mRows := 960
    kCols := 960
    bBits := 3
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 2896
    maxBiasedWeight := 109
    empDriftNum := 2237194
    empDriftDen := 100000
    certBoundNum := 28177703503
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 59218, editEnergyNum := 1, quantEnergyNum := 4436, youngP := 1, youngQ := 16, bandBoundNum := 280115945 },
      { lamBarNum := 12625, editEnergyNum := 1, quantEnergyNum := 137453, youngP := 1, youngQ := 16, bandBoundNum := 1844017758 },
      { lamBarNum := 2763, editEnergyNum := 1, quantEnergyNum := 573320, youngP := 1, youngQ := 16, bandBoundNum := 1683135329 },
      { lamBarNum := 619, editEnergyNum := 1, quantEnergyNum := 2654266, youngP := 1, youngQ := 16, bandBoundNum := 1745688093 },
      { lamBarNum := 139, editEnergyNum := 292985, quantEnergyNum := 7895211, youngP := 3, youngQ := 16, bandBoundNum := 1561127728 },
      { lamBarNum := 82, editEnergyNum := 1635307, quantEnergyNum := 217490222, youngP := 1, youngQ := 12, bandBoundNum := 21063618650 }
    ] }

theorem smollm2_L7_self_attn_o_proj_3bit_valid : pcwsc_layer_cert_valid cert_L7_self_attn_o_proj_3bit :=
  layerCertCheck_sound rfl

def cert_L11_self_attn_k_proj_3bit : LayerCert :=
  { layerId := 113
    mRows := 320
    kCols := 960
    bBits := 3
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 2896
    maxBiasedWeight := 109
    empDriftNum := 1319470
    empDriftDen := 100000
    certBoundNum := 18412768696
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 30413, editEnergyNum := 1, quantEnergyNum := 1189, youngP := 1, youngQ := 16, bandBoundNum := 38938145 },
      { lamBarNum := 4508, editEnergyNum := 1, quantEnergyNum := 17696, youngP := 1, youngQ := 16, bandBoundNum := 84836052 },
      { lamBarNum := 750, editEnergyNum := 1, quantEnergyNum := 919145, youngP := 1, youngQ := 16, bandBoundNum := 732456422 },
      { lamBarNum := 239, editEnergyNum := 1, quantEnergyNum := 8287757, youngP := 1, youngQ := 16, bandBoundNum := 2104576357 },
      { lamBarNum := 48, editEnergyNum := 131768, quantEnergyNum := 31188762, youngP := 1, youngQ := 16, bandBoundNum := 1698149550 },
      { lamBarNum := 15, editEnergyNum := 964867, quantEnergyNum := 847546421, youngP := 1, youngQ := 16, bandBoundNum := 13753812170 }
    ] }

theorem smollm2_L11_self_attn_k_proj_3bit_valid : pcwsc_layer_cert_valid cert_L11_self_attn_k_proj_3bit :=
  layerCertCheck_sound rfl

def cert_L15_mlp_down_proj_3bit : LayerCert :=
  { layerId := 153
    mRows := 960
    kCols := 2560
    bBits := 3
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 7696
    maxBiasedWeight := 109
    empDriftNum := 930507
    empDriftDen := 10000
    certBoundNum := 23278082996
    certBoundDen := 100000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 45964, editEnergyNum := 1, quantEnergyNum := 493, youngP := 1, youngQ := 16, bandBoundNum := 24857906 },
      { lamBarNum := 16118, editEnergyNum := 1, quantEnergyNum := 11505, youngP := 1, youngQ := 16, bandBoundNum := 197301446 },
      { lamBarNum := 6097, editEnergyNum := 1, quantEnergyNum := 47251, youngP := 1, youngQ := 16, bandBoundNum := 306198581 },
      { lamBarNum := 2353, editEnergyNum := 1, quantEnergyNum := 150146, youngP := 1, youngQ := 16, bandBoundNum := 375414386 },
      { lamBarNum := 858, editEnergyNum := 1, quantEnergyNum := 183057, youngP := 1, youngQ := 16, bandBoundNum := 166893924 },
      { lamBarNum := 318, editEnergyNum := 807196, quantEnergyNum := 55617671, youngP := 1, youngQ := 8, bandBoundNum := 22207416753 }
    ] }

theorem smollm2_L15_mlp_down_proj_3bit_valid : pcwsc_layer_cert_valid cert_L15_mlp_down_proj_3bit :=
  layerCertCheck_sound rfl

def cert_L19_self_attn_v_proj_3bit : LayerCert :=
  { layerId := 193
    mRows := 320
    kCols := 960
    bBits := 3
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 2896
    maxBiasedWeight := 109
    empDriftNum := 4667502
    empDriftDen := 1000000
    certBoundNum := 73553236591
    certBoundDen := 10000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 27303, editEnergyNum := 1, quantEnergyNum := 7411, youngP := 1, youngQ := 16, bandBoundNum := 215453093 },
      { lamBarNum := 4710, editEnergyNum := 1, quantEnergyNum := 289359, youngP := 1, youngQ := 16, bandBoundNum := 1448141016 },
      { lamBarNum := 639, editEnergyNum := 1, quantEnergyNum := 3601660, youngP := 1, youngQ := 16, bandBoundNum := 2445312900 },
      { lamBarNum := 175, editEnergyNum := 1, quantEnergyNum := 53010083, youngP := 1, youngQ := 16, bandBoundNum := 9856565283 },
      { lamBarNum := 33, editEnergyNum := 891775, quantEnergyNum := 280007999, youngP := 1, youngQ := 16, bandBoundNum := 10318066240 },
      { lamBarNum := 7, editEnergyNum := 6395319, quantEnergyNum := 6522172114, youngP := 1, youngQ := 16, bandBoundNum := 49269698059 }
    ] }

theorem smollm2_L19_self_attn_v_proj_3bit_valid : pcwsc_layer_cert_valid cert_L19_self_attn_v_proj_3bit :=
  layerCertCheck_sound rfl

def cert_L23_self_attn_q_proj_3bit : LayerCert :=
  { layerId := 233
    mRows := 960
    kCols := 960
    bBits := 3
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 2896
    maxBiasedWeight := 109
    empDriftNum := 3026503
    empDriftDen := 100000
    certBoundNum := 41452899315
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 29144, editEnergyNum := 1, quantEnergyNum := 2047, youngP := 1, youngQ := 16, bandBoundNum := 63881827 },
      { lamBarNum := 4568, editEnergyNum := 1, quantEnergyNum := 69460, youngP := 1, youngQ := 16, bandBoundNum := 337201766 },
      { lamBarNum := 1172, editEnergyNum := 1, quantEnergyNum := 2938221, youngP := 1, youngQ := 16, bandBoundNum := 3658839625 },
      { lamBarNum := 241, editEnergyNum := 1, quantEnergyNum := 18398039, youngP := 1, youngQ := 16, bandBoundNum := 4711051959 },
      { lamBarNum := 50, editEnergyNum := 842230, quantEnergyNum := 72011736, youngP := 1, youngQ := 8, bandBoundNum := 4429663650 },
      { lamBarNum := 13, editEnergyNum := 4157067, quantEnergyNum := 1978899452, youngP := 1, youngQ := 16, bandBoundNum := 28252260488 }
    ] }

theorem smollm2_L23_self_attn_q_proj_3bit_valid : pcwsc_layer_cert_valid cert_L23_self_attn_q_proj_3bit :=
  layerCertCheck_sound rfl

def cert_L27_self_attn_k_proj_3bit : LayerCert :=
  { layerId := 273
    mRows := 320
    kCols := 960
    bBits := 3
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 2896
    maxBiasedWeight := 109
    empDriftNum := 1471619
    empDriftDen := 100000
    certBoundNum := 17499490331
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 26901, editEnergyNum := 1, quantEnergyNum := 731, youngP := 1, youngQ := 16, bandBoundNum := 21350988 },
      { lamBarNum := 4323, editEnergyNum := 1, quantEnergyNum := 49873, youngP := 1, youngQ := 16, bandBoundNum := 229149532 },
      { lamBarNum := 1146, editEnergyNum := 1, quantEnergyNum := 1388092, youngP := 1, youngQ := 16, bandBoundNum := 1690195004 },
      { lamBarNum := 267, editEnergyNum := 1, quantEnergyNum := 5997664, youngP := 1, youngQ := 16, bandBoundNum := 1701466845 },
      { lamBarNum := 59, editEnergyNum := 197794, quantEnergyNum := 15499779, youngP := 1, youngQ := 8, bandBoundNum := 1133826446 },
      { lamBarNum := 25, editEnergyNum := 1047814, quantEnergyNum := 462237386, youngP := 1, youngQ := 16, bandBoundNum := 12723501516 }
    ] }

theorem smollm2_L27_self_attn_k_proj_3bit_valid : pcwsc_layer_cert_valid cert_L27_self_attn_k_proj_3bit :=
  layerCertCheck_sound rfl

def cert_L30_self_attn_o_proj_3bit : LayerCert :=
  { layerId := 303
    mRows := 960
    kCols := 960
    bBits := 3
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 2896
    maxBiasedWeight := 109
    empDriftNum := 925719
    empDriftDen := 1000
    certBoundNum := 11490760156
    certBoundDen := 10000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 10070, editEnergyNum := 1, quantEnergyNum := 503, youngP := 1, youngQ := 16, bandBoundNum := 5552976 },
      { lamBarNum := 2156, editEnergyNum := 1, quantEnergyNum := 88355, youngP := 1, youngQ := 16, bandBoundNum := 202435869 },
      { lamBarNum := 474, editEnergyNum := 1, quantEnergyNum := 682498, youngP := 1, youngQ := 16, bandBoundNum := 343731114 },
      { lamBarNum := 130, editEnergyNum := 1, quantEnergyNum := 4122966, youngP := 1, youngQ := 16, bandBoundNum := 569486889 },
      { lamBarNum := 31, editEnergyNum := 414336, quantEnergyNum := 12125222, youngP := 3, youngQ := 16, bandBoundNum := 527707703 },
      { lamBarNum := 23, editEnergyNum := 1261423, quantEnergyNum := 382552602, youngP := 1, youngQ := 16, bandBoundNum := 9841845605 }
    ] }

theorem smollm2_L30_self_attn_o_proj_3bit_valid : pcwsc_layer_cert_valid cert_L30_self_attn_o_proj_3bit :=
  layerCertCheck_sound rfl

def cert_L3_self_attn_v_proj_2bit_A8_dual : LayerCert :=
  { layerId := 302
    mRows := 320
    kCols := 960
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 1936
    maxBiasedWeight := 109
    empDriftNum := 766159
    empDriftDen := 100000
    certBoundNum := 12993236323
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 18622, editEnergyNum := 1, quantEnergyNum := 3136, youngP := 1, youngQ := 16, bandBoundNum := 62365078 },
      { lamBarNum := 1795, editEnergyNum := 1, quantEnergyNum := 59562, youngP := 1, youngQ := 16, bandBoundNum := 113626417 },
      { lamBarNum := 425, editEnergyNum := 1, quantEnergyNum := 1023192, youngP := 1, youngQ := 16, bandBoundNum := 462042363 },
      { lamBarNum := 154, editEnergyNum := 1, quantEnergyNum := 19857557, youngP := 1, youngQ := 16, bandBoundNum := 3249195383 },
      { lamBarNum := 35, editEnergyNum := 28345, quantEnergyNum := 51604178, youngP := 1, youngQ := 16, bandBoundNum := 1935895645 },
      { lamBarNum := 8, editEnergyNum := 148806, quantEnergyNum := 841161626, youngP := 1, youngQ := 16, bandBoundNum := 7170111437 }
    ] }

theorem smollm2_L3_self_attn_v_proj_2bit_A8_dual_valid : pcwsc_layer_cert_valid cert_L3_self_attn_v_proj_2bit_A8_dual :=
  layerCertCheck_sound rfl

def cert_L7_self_attn_o_proj_2bit_A8_dual : LayerCert :=
  { layerId := 702
    mRows := 960
    kCols := 960
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 1936
    maxBiasedWeight := 109
    empDriftNum := 5947728
    empDriftDen := 100000
    certBoundNum := 84093466311
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 59218, editEnergyNum := 1, quantEnergyNum := 37515, youngP := 1, youngQ := 16, bandBoundNum := 2361417681 },
      { lamBarNum := 12625, editEnergyNum := 1, quantEnergyNum := 603010, youngP := 1, youngQ := 16, bandBoundNum := 8089028454 },
      { lamBarNum := 2763, editEnergyNum := 1, quantEnergyNum := 3446674, youngP := 1, youngQ := 16, bandBoundNum := 10118404750 },
      { lamBarNum := 619, editEnergyNum := 1, quantEnergyNum := 16118015, youngP := 1, youngQ := 16, bandBoundNum := 10600627514 },
      { lamBarNum := 139, editEnergyNum := 292985, quantEnergyNum := 38950400, youngP := 1, youngQ := 12, bandBoundNum := 6394704962 },
      { lamBarNum := 67, editEnergyNum := 1635307, quantEnergyNum := 627451003, youngP := 1, youngQ := 16, bandBoundNum := 46529282950 }
    ] }

theorem smollm2_L7_self_attn_o_proj_2bit_A8_dual_valid : pcwsc_layer_cert_valid cert_L7_self_attn_o_proj_2bit_A8_dual :=
  layerCertCheck_sound rfl

def cert_L11_self_attn_k_proj_2bit_A8_dual : LayerCert :=
  { layerId := 1102
    mRows := 320
    kCols := 960
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 1936
    maxBiasedWeight := 109
    empDriftNum := 4126904
    empDriftDen := 100000
    certBoundNum := 68377249911
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 30413, editEnergyNum := 1, quantEnergyNum := 14265, youngP := 1, youngQ := 16, bandBoundNum := 461473557 },
      { lamBarNum := 4508, editEnergyNum := 1, quantEnergyNum := 198300, youngP := 1, youngQ := 16, bandBoundNum := 949884061 },
      { lamBarNum := 750, editEnergyNum := 1, quantEnergyNum := 5695701, youngP := 1, youngQ := 16, bandBoundNum := 4538774485 },
      { lamBarNum := 239, editEnergyNum := 1, quantEnergyNum := 62103416, youngP := 1, youngQ := 16, bandBoundNum := 15770390264 },
      { lamBarNum := 48, editEnergyNum := 131768, quantEnergyNum := 185525871, youngP := 1, youngQ := 16, bandBoundNum := 9569342109 },
      { lamBarNum := 13, editEnergyNum := 964867, quantEnergyNum := 2669621707, youngP := 1, youngQ := 16, bandBoundNum := 37087385435 }
    ] }

theorem smollm2_L11_self_attn_k_proj_2bit_A8_dual_valid : pcwsc_layer_cert_valid cert_L11_self_attn_k_proj_2bit_A8_dual :=
  layerCertCheck_sound rfl

def cert_L15_mlp_down_proj_2bit_A8_dual : LayerCert :=
  { layerId := 1502
    mRows := 960
    kCols := 2560
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 5136
    maxBiasedWeight := 109
    empDriftNum := 3142977
    empDriftDen := 10000
    certBoundNum := 82003667389
    certBoundDen := 100000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 45964, editEnergyNum := 1, quantEnergyNum := 4213, youngP := 1, youngQ := 16, bandBoundNum := 206530616 },
      { lamBarNum := 16118, editEnergyNum := 1, quantEnergyNum := 83793, youngP := 1, youngQ := 16, bandBoundNum := 1435260554 },
      { lamBarNum := 6097, editEnergyNum := 1, quantEnergyNum := 383125, youngP := 1, youngQ := 16, bandBoundNum := 2482011345 },
      { lamBarNum := 2353, editEnergyNum := 1, quantEnergyNum := 1162530, youngP := 1, youngQ := 16, bandBoundNum := 2906437660 },
      { lamBarNum := 858, editEnergyNum := 1, quantEnergyNum := 1350007, youngP := 1, youngQ := 16, bandBoundNum := 1230714718 },
      { lamBarNum := 318, editEnergyNum := 807196, quantEnergyNum := 205339285, youngP := 1, youngQ := 16, bandBoundNum := 73742712496 }
    ] }

theorem smollm2_L15_mlp_down_proj_2bit_A8_dual_valid : pcwsc_layer_cert_valid cert_L15_mlp_down_proj_2bit_A8_dual :=
  layerCertCheck_sound rfl

def cert_L19_self_attn_v_proj_2bit_A8_dual : LayerCert :=
  { layerId := 1902
    mRows := 320
    kCols := 960
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 1936
    maxBiasedWeight := 109
    empDriftNum := 1529543
    empDriftDen := 100000
    certBoundNum := 31938861147
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 27303, editEnergyNum := 1, quantEnergyNum := 11373, youngP := 1, youngQ := 16, bandBoundNum := 330388484 },
      { lamBarNum := 4710, editEnergyNum := 1, quantEnergyNum := 271157, youngP := 1, youngQ := 16, bandBoundNum := 1357051382 },
      { lamBarNum := 639, editEnergyNum := 1, quantEnergyNum := 2567648, youngP := 1, youngQ := 16, bandBoundNum := 1743283377 },
      { lamBarNum := 175, editEnergyNum := 1, quantEnergyNum := 39574698, youngP := 1, youngQ := 16, bandBoundNum := 7358423385 },
      { lamBarNum := 33, editEnergyNum := 89178, quantEnergyNum := 158654756, youngP := 1, youngQ := 16, bandBoundNum := 5612861241 },
      { lamBarNum := 7, editEnergyNum := 639532, quantEnergyNum := 2078756164, youngP := 1, youngQ := 16, bandBoundNum := 15536853278 }
    ] }

theorem smollm2_L19_self_attn_v_proj_2bit_A8_dual_valid : pcwsc_layer_cert_valid cert_L19_self_attn_v_proj_2bit_A8_dual :=
  layerCertCheck_sound rfl

def cert_L23_self_attn_q_proj_2bit_A8_dual : LayerCert :=
  { layerId := 2302
    mRows := 960
    kCols := 960
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 1936
    maxBiasedWeight := 109
    empDriftNum := 886359
    empDriftDen := 10000
    certBoundNum := 15517602779
    certBoundDen := 100000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 29144, editEnergyNum := 1, quantEnergyNum := 2775, youngP := 1, youngQ := 16, bandBoundNum := 86424711 },
      { lamBarNum := 4568, editEnergyNum := 1, quantEnergyNum := 66234, youngP := 1, youngQ := 16, bandBoundNum := 321544375 },
      { lamBarNum := 1172, editEnergyNum := 1, quantEnergyNum := 1912782, youngP := 1, youngQ := 16, bandBoundNum := 2381911710 },
      { lamBarNum := 241, editEnergyNum := 1, quantEnergyNum := 12898318, youngP := 1, youngQ := 16, bandBoundNum := 3302779650 },
      { lamBarNum := 50, editEnergyNum := 84223, quantEnergyNum := 40448705, youngP := 1, youngQ := 16, bandBoundNum := 2220427004 },
      { lamBarNum := 11, editEnergyNum := 415707, quantEnergyNum := 609777807, youngP := 1, youngQ := 16, bandBoundNum := 7204515329 }
    ] }

theorem smollm2_L23_self_attn_q_proj_2bit_A8_dual_valid : pcwsc_layer_cert_valid cert_L23_self_attn_q_proj_2bit_A8_dual :=
  layerCertCheck_sound rfl

def cert_L27_self_attn_k_proj_2bit_A8_dual : LayerCert :=
  { layerId := 2702
    mRows := 320
    kCols := 960
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 1936
    maxBiasedWeight := 109
    empDriftNum := 4431485
    empDriftDen := 100000
    certBoundNum := 64650948224
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 26901, editEnergyNum := 1, quantEnergyNum := 9024, youngP := 1, youngQ := 16, bandBoundNum := 258384105 },
      { lamBarNum := 4323, editEnergyNum := 1, quantEnergyNum := 582246, youngP := 1, youngQ := 16, bandBoundNum := 2674438541 },
      { lamBarNum := 1146, editEnergyNum := 1, quantEnergyNum := 11125034, youngP := 1, youngQ := 16, bandBoundNum := 13546139007 },
      { lamBarNum := 267, editEnergyNum := 1, quantEnergyNum := 43288713, youngP := 1, youngQ := 16, bandBoundNum := 12280471309 },
      { lamBarNum := 59, editEnergyNum := 197794, quantEnergyNum := 89328861, youngP := 1, youngQ := 16, bandBoundNum := 5798190356 },
      { lamBarNum := 19, editEnergyNum := 1047814, quantEnergyNum := 1473925993, youngP := 1, youngQ := 16, bandBoundNum := 30093324906 }
    ] }

theorem smollm2_L27_self_attn_k_proj_2bit_A8_dual_valid : pcwsc_layer_cert_valid cert_L27_self_attn_k_proj_2bit_A8_dual :=
  layerCertCheck_sound rfl

def cert_L30_self_attn_o_proj_2bit_A8_dual : LayerCert :=
  { layerId := 3002
    mRows := 960
    kCols := 960
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 1936
    maxBiasedWeight := 109
    empDriftNum := 2498283
    empDriftDen := 1000
    certBoundNum := 34391674637
    certBoundDen := 10000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 10070, editEnergyNum := 1, quantEnergyNum := 7911, youngP := 1, youngQ := 16, bandBoundNum := 84813946 },
      { lamBarNum := 2156, editEnergyNum := 1, quantEnergyNum := 866042, youngP := 1, youngQ := 16, bandBoundNum := 1983922364 },
      { lamBarNum := 474, editEnergyNum := 1, quantEnergyNum := 5394000, youngP := 1, youngQ := 16, bandBoundNum := 2716561308 },
      { lamBarNum := 130, editEnergyNum := 1, quantEnergyNum := 27465722, youngP := 1, youngQ := 16, bandBoundNum := 3793705062 },
      { lamBarNum := 31, editEnergyNum := 414336, quantEnergyNum := 64125896, youngP := 1, youngQ := 12, bandBoundNum := 2320538749 },
      { lamBarNum := 19, editEnergyNum := 1261423, quantEnergyNum := 1143514233, youngP := 1, youngQ := 16, bandBoundNum := 23492133208 }
    ] }

theorem smollm2_L30_self_attn_o_proj_2bit_A8_dual_valid : pcwsc_layer_cert_valid cert_L30_self_attn_o_proj_2bit_A8_dual :=
  layerCertCheck_sound rfl

def cert_L3_self_attn_v_proj_3bit_A8_dual : LayerCert :=
  { layerId := 303
    mRows := 320
    kCols := 960
    bBits := 3
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 2896
    maxBiasedWeight := 109
    empDriftNum := 2317651
    empDriftDen := 1000000
    certBoundNum := 37516859663
    certBoundDen := 10000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 18622, editEnergyNum := 1, quantEnergyNum := 6184, youngP := 1, youngQ := 16, bandBoundNum := 122672425 },
      { lamBarNum := 1795, editEnergyNum := 1, quantEnergyNum := 108435, youngP := 1, youngQ := 16, bandBoundNum := 206836392 },
      { lamBarNum := 425, editEnergyNum := 1, quantEnergyNum := 2377642, youngP := 1, youngQ := 16, bandBoundNum := 1073661191 },
      { lamBarNum := 154, editEnergyNum := 1, quantEnergyNum := 48348650, youngP := 1, youngQ := 16, bandBoundNum := 7911050475 },
      { lamBarNum := 35, editEnergyNum := 283449, quantEnergyNum := 139320652, youngP := 1, youngQ := 16, bandBoundNum := 5349638902 },
      { lamBarNum := 8, editEnergyNum := 1488053, quantEnergyNum := 2664779420, youngP := 1, youngQ := 16, bandBoundNum := 22853000278 }
    ] }

theorem smollm2_L3_self_attn_v_proj_3bit_A8_dual_valid : pcwsc_layer_cert_valid cert_L3_self_attn_v_proj_3bit_A8_dual :=
  layerCertCheck_sound rfl

def cert_L7_self_attn_o_proj_3bit_A8_dual : LayerCert :=
  { layerId := 703
    mRows := 960
    kCols := 960
    bBits := 3
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 2896
    maxBiasedWeight := 109
    empDriftNum := 2074406
    empDriftDen := 100000
    certBoundNum := 28953580423
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 59218, editEnergyNum := 1, quantEnergyNum := 7215, youngP := 1, youngQ := 16, bandBoundNum := 454968193 },
      { lamBarNum := 12625, editEnergyNum := 1, quantEnergyNum := 146147, youngP := 1, youngQ := 16, bandBoundNum := 1960639618 },
      { lamBarNum := 2763, editEnergyNum := 1, quantEnergyNum := 915133, youngP := 1, youngQ := 16, bandBoundNum := 2686591480 },
      { lamBarNum := 619, editEnergyNum := 1, quantEnergyNum := 4583082, youngP := 1, youngQ := 16, bandBoundNum := 3014246266 },
      { lamBarNum := 139, editEnergyNum := 292985, quantEnergyNum := 12355597, youngP := 1, youngQ := 6, bandBoundNum := 2288740386 },
      { lamBarNum := 71, editEnergyNum := 1635307, quantEnergyNum := 221525540, youngP := 1, youngQ := 12, bandBoundNum := 18548394480 }
    ] }

theorem smollm2_L7_self_attn_o_proj_3bit_A8_dual_valid : pcwsc_layer_cert_valid cert_L7_self_attn_o_proj_3bit_A8_dual :=
  layerCertCheck_sound rfl

def cert_L11_self_attn_k_proj_3bit_A8_dual : LayerCert :=
  { layerId := 1103
    mRows := 320
    kCols := 960
    bBits := 3
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 2896
    maxBiasedWeight := 109
    empDriftNum := 1316442
    empDriftDen := 100000
    certBoundNum := 20345571669
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 30413, editEnergyNum := 1, quantEnergyNum := 2098, youngP := 1, youngQ := 16, bandBoundNum := 68311400 },
      { lamBarNum := 4508, editEnergyNum := 1, quantEnergyNum := 43839, youngP := 1, youngQ := 16, bandBoundNum := 210054487 },
      { lamBarNum := 750, editEnergyNum := 1, quantEnergyNum := 1433465, youngP := 1, youngQ := 16, bandBoundNum := 1142305172 },
      { lamBarNum := 239, editEnergyNum := 1, quantEnergyNum := 14885464, youngP := 1, youngQ := 16, bandBoundNum := 3779981578 },
      { lamBarNum := 48, editEnergyNum := 131768, quantEnergyNum := 52405089, youngP := 1, youngQ := 16, bandBoundNum := 2780182227 },
      { lamBarNum := 13, editEnergyNum := 964867, quantEnergyNum := 879746693, youngP := 1, youngQ := 16, bandBoundNum := 12364736805 }
    ] }

theorem smollm2_L11_self_attn_k_proj_3bit_A8_dual_valid : pcwsc_layer_cert_valid cert_L11_self_attn_k_proj_3bit_A8_dual :=
  layerCertCheck_sound rfl

def cert_L15_mlp_down_proj_3bit_A8_dual : LayerCert :=
  { layerId := 1503
    mRows := 960
    kCols := 2560
    bBits := 3
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 7696
    maxBiasedWeight := 109
    empDriftNum := 1018499
    empDriftDen := 10000
    certBoundNum := 27364112303
    certBoundDen := 100000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 45964, editEnergyNum := 1, quantEnergyNum := 725, youngP := 1, youngQ := 16, bandBoundNum := 36188032 },
      { lamBarNum := 16118, editEnergyNum := 1, quantEnergyNum := 16157, youngP := 1, youngQ := 16, bandBoundNum := 276968690 },
      { lamBarNum := 6097, editEnergyNum := 1, quantEnergyNum := 79547, youngP := 1, youngQ := 16, bandBoundNum := 515414087 },
      { lamBarNum := 2353, editEnergyNum := 1, quantEnergyNum := 258005, youngP := 1, youngQ := 16, bandBoundNum := 645068627 },
      { lamBarNum := 858, editEnergyNum := 1, quantEnergyNum := 323349, youngP := 1, youngQ := 16, bandBoundNum := 294787619 },
      { lamBarNum := 318, editEnergyNum := 807196, quantEnergyNum := 65088722, youngP := 1, youngQ := 8, bandBoundNum := 25595685248 }
    ] }

theorem smollm2_L15_mlp_down_proj_3bit_A8_dual_valid : pcwsc_layer_cert_valid cert_L15_mlp_down_proj_3bit_A8_dual :=
  layerCertCheck_sound rfl

def cert_L19_self_attn_v_proj_3bit_A8_dual : LayerCert :=
  { layerId := 1903
    mRows := 320
    kCols := 960
    bBits := 3
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 2896
    maxBiasedWeight := 109
    empDriftNum := 4612472
    empDriftDen := 1000000
    certBoundNum := 90467413378
    certBoundDen := 10000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 27303, editEnergyNum := 1, quantEnergyNum := 14539, youngP := 1, youngQ := 16, bandBoundNum := 422232363 },
      { lamBarNum := 4710, editEnergyNum := 1, quantEnergyNum := 525081, youngP := 1, youngQ := 16, bandBoundNum := 2627782300 },
      { lamBarNum := 639, editEnergyNum := 1, quantEnergyNum := 6182805, youngP := 1, youngQ := 16, bandBoundNum := 4197749033 },
      { lamBarNum := 175, editEnergyNum := 1, quantEnergyNum := 96322763, youngP := 1, youngQ := 16, bandBoundNum := 17910016721 },
      { lamBarNum := 33, editEnergyNum := 891775, quantEnergyNum := 439624250, youngP := 1, youngQ := 16, bandBoundNum := 15914611041 },
      { lamBarNum := 7, editEnergyNum := 6395319, quantEnergyNum := 6539022381, youngP := 1, youngQ := 16, bandBoundNum := 49395021920 }
    ] }

theorem smollm2_L19_self_attn_v_proj_3bit_A8_dual_valid : pcwsc_layer_cert_valid cert_L19_self_attn_v_proj_3bit_A8_dual :=
  layerCertCheck_sound rfl

def cert_L23_self_attn_q_proj_3bit_A8_dual : LayerCert :=
  { layerId := 2303
    mRows := 960
    kCols := 960
    bBits := 3
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 2896
    maxBiasedWeight := 109
    empDriftNum := 2682921
    empDriftDen := 100000
    certBoundNum := 45010768592
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 29144, editEnergyNum := 1, quantEnergyNum := 4472, youngP := 1, youngQ := 16, bandBoundNum := 138973164 },
      { lamBarNum := 4568, editEnergyNum := 1, quantEnergyNum := 128935, youngP := 1, youngQ := 16, bandBoundNum := 625863679 },
      { lamBarNum := 1172, editEnergyNum := 1, quantEnergyNum := 4816724, youngP := 1, youngQ := 16, bandBoundNum := 5998045485 },
      { lamBarNum := 241, editEnergyNum := 1, quantEnergyNum := 32238396, youngP := 1, youngQ := 16, bandBoundNum := 8255048373 },
      { lamBarNum := 50, editEnergyNum := 842230, quantEnergyNum := 113452070, youngP := 1, youngQ := 12, bandBoundNum := 6692769959 },
      { lamBarNum := 11, editEnergyNum := 4157067, quantEnergyNum := 1927075628, youngP := 1, youngQ := 16, bandBoundNum := 23300067932 }
    ] }

theorem smollm2_L23_self_attn_q_proj_3bit_A8_dual_valid : pcwsc_layer_cert_valid cert_L23_self_attn_q_proj_3bit_A8_dual :=
  layerCertCheck_sound rfl

def cert_L27_self_attn_k_proj_3bit_A8_dual : LayerCert :=
  { layerId := 2703
    mRows := 320
    kCols := 960
    bBits := 3
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 2896
    maxBiasedWeight := 109
    empDriftNum := 1330321
    empDriftDen := 100000
    certBoundNum := 18361388171
    certBoundDen := 1000000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 26901, editEnergyNum := 1, quantEnergyNum := 1228, youngP := 1, youngQ := 16, bandBoundNum := 35556397 },
      { lamBarNum := 4323, editEnergyNum := 1, quantEnergyNum := 91909, youngP := 1, youngQ := 16, bandBoundNum := 422228761 },
      { lamBarNum := 1146, editEnergyNum := 1, quantEnergyNum := 2238809, youngP := 1, youngQ := 16, bandBoundNum := 2726049291 },
      { lamBarNum := 267, editEnergyNum := 1, quantEnergyNum := 10408938, youngP := 1, youngQ := 16, bandBoundNum := 2952890138 },
      { lamBarNum := 59, editEnergyNum := 197794, quantEnergyNum := 24911506, youngP := 1, youngQ := 12, bandBoundNum := 1743968424 },
      { lamBarNum := 20, editEnergyNum := 1047814, quantEnergyNum := 476444160, youngP := 1, youngQ := 16, bandBoundNum := 10480695160 }
    ] }

theorem smollm2_L27_self_attn_k_proj_3bit_A8_dual_valid : pcwsc_layer_cert_valid cert_L27_self_attn_k_proj_3bit_A8_dual :=
  layerCertCheck_sound rfl

def cert_L30_self_attn_o_proj_3bit_A8_dual : LayerCert :=
  { layerId := 3003
    mRows := 960
    kCols := 960
    bBits := 3
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 2896
    maxBiasedWeight := 109
    empDriftNum := 843226
    empDriftDen := 1000
    certBoundNum := 10868225245
    certBoundDen := 10000000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 10070, editEnergyNum := 1, quantEnergyNum := 1142, youngP := 1, youngQ := 16, bandBoundNum := 12389877 },
      { lamBarNum := 2156, editEnergyNum := 1, quantEnergyNum := 157757, youngP := 1, youngQ := 16, bandBoundNum := 361418500 },
      { lamBarNum := 474, editEnergyNum := 1, quantEnergyNum := 1221499, youngP := 1, youngQ := 16, bandBoundNum := 615185492 },
      { lamBarNum := 130, editEnergyNum := 1, quantEnergyNum := 7174098, youngP := 1, youngQ := 16, bandBoundNum := 990924497 },
      { lamBarNum := 31, editEnergyNum := 414336, quantEnergyNum := 18411485, youngP := 1, youngQ := 6, bandBoundNum := 755792953 },
      { lamBarNum := 19, editEnergyNum := 1261423, quantEnergyNum := 382666219, youngP := 1, youngQ := 16, bandBoundNum := 8132513926 }
    ] }

theorem smollm2_L30_self_attn_o_proj_3bit_A8_dual_valid : pcwsc_layer_cert_valid cert_L30_self_attn_o_proj_3bit_A8_dual :=
  layerCertCheck_sound rfl

def smollm2AllLayerCerts : List LayerCert := [cert_L3_self_attn_v_proj_2bit, cert_L7_self_attn_o_proj_2bit, cert_L11_self_attn_k_proj_2bit, cert_L15_mlp_down_proj_2bit, cert_L19_self_attn_v_proj_2bit, cert_L23_self_attn_q_proj_2bit, cert_L27_self_attn_k_proj_2bit, cert_L30_self_attn_o_proj_2bit, cert_L3_self_attn_v_proj_3bit, cert_L7_self_attn_o_proj_3bit, cert_L11_self_attn_k_proj_3bit, cert_L15_mlp_down_proj_3bit, cert_L19_self_attn_v_proj_3bit, cert_L23_self_attn_q_proj_3bit, cert_L27_self_attn_k_proj_3bit, cert_L30_self_attn_o_proj_3bit, cert_L3_self_attn_v_proj_2bit_A8_dual, cert_L7_self_attn_o_proj_2bit_A8_dual, cert_L11_self_attn_k_proj_2bit_A8_dual, cert_L15_mlp_down_proj_2bit_A8_dual, cert_L19_self_attn_v_proj_2bit_A8_dual, cert_L23_self_attn_q_proj_2bit_A8_dual, cert_L27_self_attn_k_proj_2bit_A8_dual, cert_L30_self_attn_o_proj_2bit_A8_dual, cert_L3_self_attn_v_proj_3bit_A8_dual, cert_L7_self_attn_o_proj_3bit_A8_dual, cert_L11_self_attn_k_proj_3bit_A8_dual, cert_L15_mlp_down_proj_3bit_A8_dual, cert_L19_self_attn_v_proj_3bit_A8_dual, cert_L23_self_attn_q_proj_3bit_A8_dual, cert_L27_self_attn_k_proj_3bit_A8_dual, cert_L30_self_attn_o_proj_3bit_A8_dual]

theorem smollm2_360m_all_layers_certified : allLayersValid smollm2AllLayerCerts :=
  allLayersCheck_sound rfl

end PCWSCEmittedCert
