-- SPDX-License-Identifier: Apache-2.0
import CayleyOrthogonalityCore

/-!
# Latent attention, rotary positions and centered quantization

A matrix is a function from two index sets to the integers. Each contracted
index has a list of coordinates, so a statement can cover arbitrary widths,
ragged token batches and repeated indices. All equalities are pointwise.
Scalars can be numerators on fixed common scales. Rotary and centering
identities retain their denominators explicitly.
-/

open ExactCert2

namespace ExactCert2.MLA

variable {I J K L T : Type}

/-! ## Finite contractions -/

def total (xs : List I) (x : I → Int) : Int :=
  match xs with
  | [] => 0
  | i :: is => x i + total is x

theorem total_congr (is : List I) {x y : I → Int} (h : ∀ i, x i = y i) :
    total is x = total is y := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [total, total, h i, ih]

theorem total_append (is js : List I) (x : I → Int) :
    total (is ++ js) x = total is x + total js x := by
  induction is with
  | nil => exact (izero_add _).symm
  | cons i is ih => rw [List.cons_append, total, ih, total, iadd_assoc]

theorem total_add (is : List I) (x y : I → Int) :
    total is (fun i => x i + y i) = total is x + total is y := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [total, total, total, ih, iadd_four_swap]

theorem total_sub (is : List I) (x y : I → Int) :
    total is (fun i => x i - y i) = total is x - total is y := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [total, total, total, ih, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      ineg_add, iadd_four_swap]

theorem total_lmul (is : List I) (a : Int) (x : I → Int) :
    total is (fun i => a * x i) = a * total is x := by
  induction is with
  | nil => exact (imul_zero _).symm
  | cons i is ih => rw [total, total, ih, imul_add]

theorem total_rmul (is : List I) (x : I → Int) (a : Int) :
    total is (fun i => x i * a) = total is x * a := by
  induction is with
  | nil => exact (izero_mul _).symm
  | cons i is ih => rw [total, total, ih, iadd_mul]

theorem total_swap (is : List I) (js : List J) (x : I → J → Int) :
    total is (fun i => total js (x i)) = total js (fun j => total is (fun i => x i j)) := by
  induction is with
  | nil =>
    induction js with
    | nil => rfl
    | cons j js ih =>
      change 0 = 0 + total js (fun _ => 0)
      rw [izero_add]
      exact ih
  | cons i is ih =>
    rw [total, ih]
    exact (total_add js (x i) (fun j => total is (fun i => x i j))).symm

theorem total_nonneg (is : List I) {x : I → Int} (h : ∀ i, 0 ≤ x i) : 0 ≤ total is x := by
  induction is with
  | nil => exact ile_refl_af _
  | cons i is ih => exact ile_add_nonneg (h i) ih

theorem total_mono (is : List I) {x y : I → Int} (h : ∀ i, x i ≤ y i) :
    total is x ≤ total is y := by
  induction is with
  | nil => exact ile_refl_af _
  | cons i is ih => exact iadd_le_iadd_af (h i) ih

theorem total_const (is : List I) (a : Int) :
    total is (fun _ => a) = Int.ofNat is.length * a := by
  induction is with
  | nil => exact (izero_mul _).symm
  | cons i is ih =>
    change a + total is (fun _ => a) = (Int.ofNat is.length + 1) * a
    rw [ih, iadd_mul, ione_mul, iadd_comm]

def pair (is : List I) (x y : I → Int) := total is (fun i => x i * y i)

def applyRow (is : List I) (x : I → Int) (w : I → J → Int) (j : J) :=
  pair is x (fun i => w i j)

def flip (w : I → J → Int) (j : J) (i : I) := w i j

def product (js : List J) (a : I → J → Int) (b : J → K → Int) (i : I) :=
  applyRow js (a i) b

theorem pair_symm (is : List I) (x y : I → Int) : pair is x y = pair is y x :=
  total_congr is (fun _ => imul_comm _ _)

theorem pair_add (is : List I) (x y z : I → Int) :
    pair is x (fun i => y i + z i) = pair is x y + pair is x z := by
  unfold pair
  rw [← total_add]
  exact total_congr is (fun _ => imul_add _ _ _)

theorem pair_sub (is : List I) (x y z : I → Int) :
    pair is x (fun i => y i - z i) = pair is x y - pair is x z := by
  unfold pair
  rw [← total_sub]
  exact total_congr is (fun _ => imul_sub _ _ _)

theorem pair_scale (is : List I) (x y : I → Int) (a : Int) :
    pair is (fun i => a * x i) y = a * pair is x y := by
  unfold pair
  rw [← total_lmul]
  exact total_congr is (fun _ => imul_assoc _ _ _)

theorem row_adjoint (is : List I) (js : List J)
    (x : I → Int) (w : I → J → Int) (y : J → Int) :
    pair js (applyRow is x w) y = pair is x (applyRow js y (flip w)) := by
  unfold applyRow pair flip
  calc
    _ = total js (fun j => total is (fun i => (x i * w i j) * y j)) :=
      total_congr js (fun j => (total_rmul is (fun i => x i * w i j) (y j)).symm)
    _ = _ := by
      rw [total_swap js is]
      apply total_congr
      intro i
      rw [← total_lmul]
      apply total_congr
      intro j
      rw [imul_assoc, imul_comm (w i j)]

theorem row_compose (is : List I) (js : List J) (x : I → Int)
    (a : I → J → Int) (b : J → K → Int) (k : K) :
    applyRow js (applyRow is x a) b k = applyRow is x (product js a b) k := by
  apply Eq.trans (row_adjoint is js x a (fun j => b j k))
  unfold applyRow product pair flip
  apply total_congr
  intro i
  apply congrArg (fun t => x i * t)
  exact total_congr js (fun _ => imul_comm _ _)

theorem product_assoc (js : List J) (ks : List K) (a : I → J → Int)
    (b : J → K → Int) (c : K → L → Int) (i : I) (l : L) :
    product ks (product js a b) c i l = product js a (product ks b c) i l :=
  row_compose js ks (a i) b c l

theorem product_flip (js : List J) (a : I → J → Int) (b : J → K → Int) (k : K) (i : I) :
    flip (product js a b) k i = product js (flip b) (flip a) k i :=
  pair_symm js (a i) (fun j => b j k)

/-! ## Absorption, including arbitrary value weights and affine offsets -/

variable (is : List I) (js : List J) (ks : List K) (ts : List T)

/-- The latent index is K, the attention head index is J. -/
theorem key_absorption (h : I → Int) (c : K → Int) (q : I → J → Int) (u : K → J → Int) :
    pair js (applyRow is h q) (applyRow ks c u) =
      pair ks (applyRow is h (product js q (flip u))) c := by
  rw [pair_symm, row_adjoint, pair_symm]
  apply total_congr
  intro k
  exact congrArg (fun z => z * c k) (row_compose is js h q (flip u) k)

theorem key_absorption_affine (h : I → Int) (c : K → Int) (q : I → J → Int)
    (u : K → J → Int) (bias : J → Int) :
    pair js (applyRow is h q) (fun j => applyRow ks c u j + bias j) =
      pair ks (applyRow is h (product js q (flip u))) c +
      pair is h (applyRow js bias (flip q)) := by
  rw [pair_add, key_absorption, row_adjoint is js]

theorem key_score_change (h : I → Int) (c ĉ : K → Int) (q : I → J → Int)
    (u : K → J → Int) :
    pair js (applyRow is h q) (applyRow ks c u) -
      pair js (applyRow is h q) (applyRow ks ĉ u) =
      pair ks (applyRow is h (product js q (flip u))) (fun k => c k - ĉ k) := by
  rw [key_absorption, key_absorption, pair_sub]

/-- A dot product against a weighted mixture can be accumulated from scores. -/
theorem weighted_scores (x : J → Int) (w : T → Int) (c : T → J → Int) :
    pair js x (applyRow ts w c) = pair ts w (fun t => pair js x (c t)) := by
  rw [pair_symm, row_adjoint]
  rfl

theorem latent_score_sum (h : I → Int) (c : T → K → Int) (w : T → Int)
    (q : I → J → Int) (u : K → J → Int) :
    pair ts w (fun t => pair js (applyRow is h q) (applyRow ks (c t) u)) =
      pair ks (applyRow is h (product js q (flip u))) (applyRow ts w c) := by
  rw [weighted_scores]
  exact total_congr ts (fun t => congrArg (fun z => w t * z) (key_absorption is js ks h (c t) q u))

/-- Accumulate the latent vectors first. All sums use unnormalized integer weights. -/
theorem value_absorption (w : T → Int) (c : T → K → Int) (u : K → J → Int)
    (o : J → L → Int) (l : L) :
    applyRow js (applyRow ts w (product ks c u)) o l =
      applyRow ks (applyRow ts w c) (product js u o) l := by
  rw [← row_compose ks js]
  apply total_congr
  intro j
  exact congrArg (fun z => z * o j l) (row_compose ts ks w c u j).symm

theorem weighted_bias (x : T → J → Int) (b : J → Int) (w : T → Int) (j : J) :
    applyRow ts w (fun t j => x t j + b j) j =
      applyRow ts w x j + total ts w * b j := by
  change pair ts w (fun t => x t j + b j) = _
  rw [pair_add, ← total_rmul]
  rfl

theorem value_absorption_affine (w : T → Int) (c : T → K → Int) (u : K → J → Int)
    (o : J → L → Int) (b : J → Int) (l : L) :
    applyRow js (applyRow ts w (fun t j => applyRow ks (c t) u j + b j)) o l =
      applyRow ks (applyRow ts w c) (product js u o) l + total ts w * applyRow js b o l := by
  rw [← value_absorption js ks ts]
  change pair js _ (fun j => o j l) = pair js _ _ + total ts w * pair js b _
  rw [← pair_scale, pair_symm, pair_symm js (applyRow ts w (product ks c u)),
    pair_symm js (fun j => total ts w * b j), ← pair_add]
  apply total_congr
  intro j
  exact congrArg (fun z => o j l * z) (weighted_bias ts (product ks c u) b w j)

theorem value_output_change (w : T → Int) (c ĉ : T → K → Int) (u : K → J → Int)
    (o : J → L → Int) (l : L) :
    applyRow js (applyRow ts w (product ks c u)) o l -
    applyRow js (applyRow ts w (product ks ĉ u)) o l =
      applyRow ks (applyRow ts w (fun t k => c t k - ĉ t k)) (product js u o) l := by
  rw [value_absorption, value_absorption]
  unfold applyRow
  rw [pair_symm, pair_symm ks (fun j => pair ts _ (fun i => ĉ i j)), ← pair_sub, pair_symm]
  apply total_congr
  intro k
  exact congrArg (fun z => z * product js u o k l)
    (pair_sub ts w (fun t => c t k) (fun t => ĉ t k)).symm

theorem value_tiles (us : List T) (w : T → Int) (c : T → K → Int) (u : K → J → Int)
    (o : J → L → Int) (l : L) :
    applyRow js (applyRow (ts ++ us) w (product ks c u)) o l =
      applyRow ks (applyRow ts w c) (product js u o) l +
      applyRow ks (applyRow us w c) (product js u o) l := by
  rw [value_absorption, row_compose ts ks, row_compose us ks, row_compose]
  exact total_append ts us _

/-- Each head has its own output block and its own token weights. -/
theorem multi_head_output {H : Type} (hs : List H) (w : H → T → Int) (c : T → K → Int)
    (u : H → K → J → Int) (o : H → J → L → Int) (l : L) :
    total hs (fun a => applyRow js (applyRow ts (w a) (product ks c (u a))) (o a) l) =
      total hs (fun a => applyRow ks (applyRow ts (w a) c) (product js (u a) (o a)) l) :=
  total_congr hs (fun a => value_absorption js ks ts (w a) c (u a) (o a) l)

/-! ## Rational rotary phases

A position is an iterate of a fixed rational rotation. The transpose acts
as the inverse after division by the same denominator.
-/

open ExactCert2.Cayley (Vec Mat act dot plus mul eye scale trans e f
  vec_ext mat_ext dot_comm dot_trans dot_plus act_mul act_plus act_ext mul_assoc mul_eye)

structure Rotor where
  c : Int
  s : Int
  d : Int
  positive : 0 < d
  circle : c * c + s * s = d * d

def step (r : Rotor) : Mat := Cayley.rot r.c r.s

def orbit (r : Rotor) : Nat → Mat
  | 0 => eye
  | n + 1 => mul (orbit r n) (step r)

def denom (r : Rotor) : Nat → Int
  | 0 => 1
  | n + 1 => denom r n * r.d

def rope (r : Rotor) (n : Nat) := act (orbit r n)

theorem denom_pos (r : Rotor) (n : Nat) : 0 < denom r n := by
  induction n with
  | zero => exact (ilt_iff_exists_succ 0 1).mpr ⟨0, rfl⟩
  | succ n ih => exact imul_pos_af ih r.positive

theorem denom_add (r : Rotor) (m n : Nat) : denom r (m + n) = denom r m * denom r n := by
  induction n with
  | zero => exact (imul_one _).symm
  | succ n ih =>
    change denom r (m+n) * r.d = denom r m * (denom r n * r.d)
    rw [ih, imul_assoc]

theorem orbit_add (r : Rotor) (m n : Nat) : orbit r (m + n) = mul (orbit r m) (orbit r n) := by
  induction n with
  | zero => exact (mul_eye _).symm
  | succ n ih =>
    change mul (orbit r (m + n)) (step r) = mul (orbit r m) (mul (orbit r n) (step r))
    rw [ih, mul_assoc]

theorem rope_add (r : Rotor) (m n : Nat) (x : Vec) :
    rope r (m+n) x = rope r m (rope r n x) := by
  unfold rope
  rw [orbit_add, act_mul]

theorem rope_zero (r : Rotor) (x : Vec) : rope r 0 x = x := by
  change act eye x = x
  conv => lhs; simp only [act, eye, ione_mul, izero_mul, izero_add, iadd_zero]

theorem step_dot (r : Rotor) (x y : Vec) :
    dot (act (step r) x) (act (step r) y) = (r.d * r.d) * dot x y := by
  rw [← r.circle]
  exact Cayley.rot_dot r.c r.s x y

theorem rope_inner (r : Rotor) (n : Nat) (x y : Vec) :
    dot (rope r n x) (rope r n y) = (denom r n * denom r n) * dot x y := by
  induction n generalizing x y with
  | zero =>
    rw [rope_zero, rope_zero]
    exact (ione_mul _).symm
  | succ n ih =>
    change dot (act (mul (orbit r n) (step r)) x) (act (mul (orbit r n) (step r)) y) =
      (denom r n * r.d * (denom r n * r.d)) * dot x y
    rw [act_mul, act_mul, imul_four_swap, imul_assoc]
    exact (ih _ _).trans (congrArg (fun z => (denom r n * denom r n) * z) (step_dot r x y))

/-- Both positions may be translated by a common offset. -/
theorem rope_shift (r : Rotor) (a m n : Nat) (q k : Vec) :
    dot (rope r (a+m) q) (rope r (a+n) k) =
      (denom r a * denom r a) * dot (rope r m q) (rope r n k) := by
  rw [rope_add, rope_add, rope_inner]

theorem relative_forward (r : Rotor) (m d : Nat) (q k : Vec) :
    dot (rope r m q) (rope r (m+d) k) = (denom r m * denom r m) * dot q (rope r d k) := by
  rw [rope_add, rope_inner]

theorem relative_backward (r : Rotor) (n d : Nat) (q k : Vec) :
    dot (rope r (n+d) q) (rope r n k) =
      (denom r n * denom r n) * dot q (act (trans (orbit r d)) k) := by
  rw [rope_add, rope_inner]
  exact congrArg _ (dot_trans _ _ _)

/-- The relative matrix uses the common denominator dₘ dₙ, for either ordering. -/
theorem relative_score (r : Rotor) (m n : Nat) (q k : Vec) :
    dot (rope r m q) (rope r n k) = dot q (act (mul (trans (orbit r m)) (orbit r n)) k) := by
  unfold rope
  rw [dot_trans, act_mul]

/-- For a signed offset n − m, only one of the two truncated differences
can be positive. Cross multiplication cancels the shared prefix exactly. -/
theorem relative_difference (r : Rotor) (m n : Nat) (q k : Vec) :
    dot (rope r m q) (rope r n k) * (denom r (m-n) * denom r (n-m)) =
      (denom r m * denom r n) *
        dot q (act (mul (trans (orbit r (m-n))) (orbit r (n-m))) k) := by
  obtain ⟨a, ha, hb⟩ : ∃ a, m = a + (m-n) ∧ n = a + (n-m) := by
    cases Nat.le_total m n with
    | inl h =>
      obtain ⟨d, hd⟩ := nat_exists_add_of_le h
      rw [← hd, nat_sub_add_left_af, nat_add_sub_left_af]
      exact ⟨m, rfl, rfl⟩
    | inr h =>
      obtain ⟨d, hd⟩ := nat_exists_add_of_le h
      rw [← hd, nat_sub_add_left_af, nat_add_sub_left_af]
      exact ⟨n, rfl, rfl⟩
  have shifted (i j : Nat) :
      dot (rope r (a+i) q) (rope r (a+j) k) * (denom r i * denom r j) =
        (denom r (a+i) * denom r (a+j)) * dot (rope r i q) (rope r j k) := by
    rw [rope_shift, denom_add, denom_add, imul_four_swap (denom r a) (denom r i),
      imul_assoc (denom r a * denom r a), imul_assoc (denom r a * denom r a),
      imul_comm (dot _ _)]
  have h := shifted (m-n) (n-m)
  rw [← ha, ← hb, relative_score r (m-n) (n-m)] at h
  exact h

theorem affine_key (r : Rotor) (m : Nat) (w : Mat) (h b : Vec) :
    rope r m (plus (act w h) b) = plus (rope r m (act w h)) (rope r m b) :=
  act_plus _ _ _

theorem affine_score (r : Rotor) (m d : Nat) (w : Mat) (q h b : Vec) :
    dot (rope r m q) (rope r (m+d) (plus (act w h) b)) =
      (denom r m * denom r m) *
        (dot q (act (mul (orbit r d) w) h) + dot q (rope r d b)) := by
  rw [relative_forward, affine_key, dot_plus, act_mul]
  rfl

/-- The two channels of a decoupled head share no latent rotation. The content
part uses the precomputed matrix while the rotary part depends on the offset. -/
theorem decoupled_score (h : I → Int) (c : K → Int) (q : I → J → Int) (u : K → J → Int)
    (r : Rotor) (m d : Nat) (x y : Vec) :
    denom r m * denom r (m+d) * pair js (applyRow is h q) (applyRow ks c u) +
      dot (rope r m x) (rope r (m+d) y) =
    (denom r m * denom r m) *
      (denom r d * pair ks (applyRow is h (product js q (flip u))) c +
        dot x (rope r d y)) := by
  rw [key_absorption, relative_forward, denom_add, ← imul_assoc, imul_add, ← imul_assoc]

/-! ## When may the key projection cross the rotary channel? -/

theorem dot_separates {x y : Vec} (h : ∀ q, dot q x = dot q y) : x = y := by
  have a := h e
  have b := h f
  simp only [dot, e, f, ione_mul, izero_mul, iadd_zero, izero_add] at a b
  exact vec_ext a b

theorem scores_determine_projection {u v : Mat}
    (h : ∀ q x, dot q (act u x) = dot q (act v x)) : u = v :=
  act_ext (fun x => dot_separates (fun q => h q x))

theorem step_commutes_iff {r : Rotor} (hs : r.s ≠ 0) (u : Mat) :
    mul (step r) u = mul u (step r) ↔ u = Cayley.rot u.a u.c := by
  constructor
  · intro h
    have x : r.c*u.a + -r.s*u.c = u.a*r.c + u.b*r.s := congrArg Mat.a h
    have y : r.s*u.a + r.c*u.c = u.c*r.c + u.d*r.s := congrArg Mat.c h
    rw [imul_comm u.a, imul_comm u.b, ineg_mul, ← imul_neg] at x
    rw [imul_comm u.c, imul_comm u.d, iadd_comm (r.c*u.c)] at y
    exact mat_ext rfl (imul_cancel_ne_zero_af hs (iadd_left_cancel x).symm)
      rfl (imul_cancel_ne_zero_af hs (iadd_right_cancel y).symm)
  · intro h
    conv => lhs; rhs; rw [h]
    conv => rhs; lhs; rw [h]
    exact Cayley.rot_commute _ _ _ _

theorem orbit_commutes (r : Rotor) {u : Mat} (h : mul (step r) u = mul u (step r)) (n : Nat) :
    mul (orbit r n) u = mul u (orbit r n) := by
  induction n with
  | zero => exact (Cayley.eye_mul _).trans (mul_eye _).symm
  | succ n ih =>
    change mul (mul (orbit r n) (step r)) u = mul u (mul (orbit r n) (step r))
    rw [mul_assoc, h, ← mul_assoc, ih, mul_assoc]

theorem coupled_score_iff (r : Rotor) (u : Mat) :
    (∀ n q x, dot q (rope r n (act u x)) = dot q (act u (rope r n x))) ↔
    mul (step r) u = mul u (step r) := by
  constructor
  · intro h
    apply scores_determine_projection
    intro q x
    have a := h 1 q x
    change dot q (act (mul eye (step r)) (act u x)) =
      dot q (act u (act (mul eye (step r)) x)) at a
    rw [Cayley.eye_mul] at a
    rw [act_mul, act_mul]
    exact a
  · intro h n q x
    unfold rope
    rw [← act_mul, orbit_commutes r h, act_mul]

/-- Even allowing a different fixed projection on the rotated latents does
not enlarge the set of possible projections. Position zero identifies it. -/
theorem fixed_absorption_iff (r : Rotor) (u : Mat) :
    (∃ v, ∀ n q x, dot q (rope r n (act u x)) = dot q (act v (rope r n x))) ↔
    mul (step r) u = mul u (step r) := by
  constructor
  · rintro ⟨v,h⟩
    have uv : u = v := by
      apply scores_determine_projection
      intro q x
      have a := h 0 q x
      rw [rope_zero, rope_zero] at a
      exact a
    rw [← uv] at h
    exact (coupled_score_iff r u).mp h
  · intro h
    exact ⟨u, (coupled_score_iff r u).mpr h⟩

def quarter : Rotor := ⟨0, 1, 1, (ilt_iff_exists_succ 0 1).mpr ⟨0,rfl⟩, rfl⟩

def stretch : Mat := ⟨2,0,0,1⟩

theorem coupled_obstruction :
    mul (step quarter) stretch ≠ mul stretch (step quarter) := by
  intro h
  have a : (2 : Int) = 1 := congrArg Mat.c h
  exact Nat.noConfusion (Nat.succ.inj (Int.ofNat.inj a))

theorem naive_score_mismatch :
    dot f (rope quarter 1 (act stretch e)) = 2 ∧
    dot f (act stretch (rope quarter 1 e)) = 1 ∧
    dot f (rope quarter 1 (act stretch e)) ≠ dot f (act stretch (rope quarter 1 e)) :=
  ⟨rfl, rfl, fun h => Nat.noConfusion (Nat.succ.inj (Int.ofNat.inj (show (2 : Int) = 1 from h)))⟩

theorem no_fixed_absorption :
    ¬∃ v, ∀ n q x, dot q (rope quarter n (act stretch x)) = dot q (act v (rope quarter n x)) :=
  fun h => coupled_obstruction ((fixed_absorption_iff _ _).mp h)

/-! ## Translation, orthogonality and mean-square error

For n entries the centered numerator is n times the original entry minus
the sum. The common denominator n is retained even when the mean would
be integral. All polynomial statements also hold for an empty batch.
-/

def size (ts : List T) := Int.ofNat ts.length
def centered (ts : List T) (x : T → Int) (t : T) := size ts * x t - total ts x
def energy (ts : List T) (x : T → Int) := pair ts x x

theorem centered_sum (x : T → Int) : total ts (centered ts x) = 0 := by
  unfold centered size
  rw [total_sub, total_lmul, total_const, isub_self]

theorem centered_orthogonal (x : T → Int) (b : Int) :
    pair ts (centered ts x) (fun _ => b) = 0 := by
  unfold pair
  rw [total_rmul, centered_sum, izero_mul]

theorem centered_difference (x y : T → Int) (t : T) :
    centered ts (fun i => x i - y i) t = centered ts x t - centered ts y t := by
  unfold centered
  rw [total_sub, imul_sub]
  open PExpr in
    exact poly_eq_of_norm (values [size ts * x t, size ts * y t, total ts x, total ts y])
      (var 0 - var 1 - (var 2 - var 3)) (var 0 - var 2 - (var 1 - var 3)) rfl

theorem centered_translation (x : T → Int) (b : Int) (t : T) :
    centered ts (fun i => x i + b) t = centered ts x t := by
  unfold centered size
  rw [total_add ts x (fun _ => b), total_const, imul_add,
    Int.sub_eq_add_neg, ineg_add, iadd_four_swap, iadd_neg_right, iadd_zero]
  rfl

theorem centered_scale (x : T → Int) (a : Int) (t : T) :
    centered ts (fun i => a * x i) t = a * centered ts x t := by
  unfold centered
  rw [total_lmul, imul_sub, ← imul_assoc, imul_comm (size ts), imul_assoc]

theorem centered_twice (x : T → Int) (t : T) :
    centered ts (centered ts x) t = size ts * centered ts x t := by
  change size ts * centered ts x t - total ts (centered ts x) = _
  rw [centered_sum, Int.sub_eq_add_neg, Int.neg_zero, iadd_zero]

theorem centered_gap (x : T → Int) (t u : T) :
    centered ts x t - centered ts x u = size ts * (x t - x u) := by
  unfold centered
  rw [imul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    ineg_add, iadd_four_swap, iadd_neg_right, iadd_zero]

theorem centered_recover (x : T → Int) (t : T) :
    centered ts x t + total ts x = size ts * x t := by
  unfold centered
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

theorem energy_congr {x y : T → Int} (h : ∀ t, x t = y t) : energy ts x = energy ts y :=
  total_congr ts (fun t => congrArg (fun z => z * z) (h t))

theorem energy_nonneg (x : T → Int) : 0 ≤ energy ts x :=
  total_nonneg ts (x := fun t => x t * x t) (fun t => isq_nonneg_af (x t))

theorem energy_scale (x : T → Int) (a : Int) :
    energy ts (fun t => a * x t) = (a * a) * energy ts x := by
  unfold energy pair
  rw [← total_lmul]
  exact total_congr ts (fun _ => imul_four_swap _ _ _ _)

theorem energy_add (x y : T → Int) :
    energy ts (fun t => x t + y t) = energy ts x + energy ts y + 2 * pair ts x y := by
  unfold energy
  rw [pair_add, pair_symm ts _ x, pair_symm ts (fun t => x t + y t) y,
    pair_add, pair_add, pair_symm ts y x, iadd_comm (pair ts x y) (pair ts y y),
    iadd_four_swap, itwo_mul]

theorem energy_offset (x : T → Int) (b : Int) :
    energy ts (fun t => centered ts x t + b) =
      energy ts (centered ts x) + size ts * (b*b) := by
  rw [energy_add ts (centered ts x) (fun _ => b), centered_orthogonal, imul_zero, iadd_zero]
  exact congrArg (fun z => energy ts (centered ts x) + z) (total_const ts (b*b))

theorem energy_pythagoras (x : T → Int) :
    (size ts * size ts) * energy ts x =
      energy ts (centered ts x) + size ts * (total ts x * total ts x) := by
  rw [← energy_scale, ← energy_offset]
  exact energy_congr ts (fun t => (centered_recover ts x t).symm)

theorem energy_minimal (x : T → Int) (b : Int) :
    energy ts (centered ts x) ≤ energy ts (fun t => centered ts x t + b) := by
  rw [energy_offset]
  have h := iadd_le_iadd_af (ile_refl_af (energy ts (centered ts x)))
    (imul_nonneg_af (ile_nonneg_ofNat ts.length) (isq_nonneg_af b))
  rw [iadd_zero] at h
  exact h

theorem weighted_centered (w x : T → Int) :
    pair ts w (centered ts x) = size ts * pair ts w x - total ts w * total ts x := by
  unfold centered
  rw [pair_sub, pair_symm, pair_scale, pair_symm ts x, ← total_rmul]
  rfl

/-! ## Whole-cache certificates

A cache has rows indexed by tokens and columns by features. For a true
cache x and reconstruction y, drift is the sum of the row errors.
Correcting y by drift / n is optimal among constant per-feature offsets.
-/

def centerCache (ts : List T) (x : T → J → Int) (t : T) (j : J) :=
  centered ts (fun s => x s j) t

def drift (ts : List T) (x y : T → J → Int) (j : J) :=
  total ts (fun t => x t j) - total ts (fun t => y t j)

def loss (js : List J) (ts : List T) (x y : T → J → Int) :=
  total ts (fun t => energy js (fun j => x t j - y t j))

theorem loss_by_feature (x y : T → J → Int) :
    loss js ts x y = total js (fun j => energy ts (fun t => x t j - y t j)) :=
  total_swap ts js (fun t j => (x t j - y t j) * (x t j - y t j))

theorem cache_orthogonal (x y : T → J → Int) (b : J → Int) :
    total ts (fun t => pair js (fun j => centerCache ts x t j - centerCache ts y t j) b) = 0 := by
  unfold pair
  rw [total_swap]
  calc
    _ = total js (fun _ => 0) := by
      apply total_congr
      intro j
      rw [total_rmul, total_sub]
      change (total ts (centered ts (fun t => x t j)) -
        total ts (centered ts (fun t => y t j))) * b j = 0
      rw [centered_sum, centered_sum, isub_self, izero_mul]
    _ = 0 := (total_const js 0).trans (imul_zero _)

/-- Orthogonal decomposition of n² times the error into variation and drift. -/
theorem cache_pythagoras (x y : T → J → Int) :
    (size ts * size ts) * loss js ts x y =
      loss js ts (centerCache ts x) (centerCache ts y) + size ts * energy js (drift ts x y) := by
  rw [loss_by_feature, loss_by_feature]
  unfold energy pair
  rw [← total_lmul, ← total_lmul, ← total_add]
  apply total_congr
  intro j
  change (size ts * size ts) * energy ts (fun t => x t j - y t j) =
    energy ts (fun t => centerCache ts x t j - centerCache ts y t j) +
      size ts * (drift ts x y j * drift ts x y j)
  rw [energy_pythagoras, total_sub]
  exact congrArg (fun z => z + size ts * (drift ts x y j * drift ts x y j))
    (energy_congr ts (fun t => centered_difference ts (fun s => x s j) (fun s => y s j) t))

theorem centered_loss_bound (x y : T → J → Int) :
    loss js ts (centerCache ts x) (centerCache ts y) ≤ (size ts * size ts) * loss js ts x y := by
  rw [cache_pythagoras]
  have h := iadd_le_iadd_af (ile_refl_af (loss js ts (centerCache ts x) (centerCache ts y)))
    (imul_nonneg_af (ile_nonneg_ofNat ts.length) (energy_nonneg js (drift ts x y)))
  rw [iadd_zero] at h
  exact h

theorem centered_loss_exact (x y : T → J → Int)
    (h : ∀ j, total ts (fun t => x t j) = total ts (fun t => y t j)) :
    (size ts * size ts) * loss js ts x y =
      loss js ts (centerCache ts x) (centerCache ts y) := by
  have z : energy js (drift ts x y) = 0 := by
    rw [energy_congr js (x := drift ts x y) (y := fun _ => 0) (fun j => isub_eq_zero_iff.mpr (h j))]
    exact (total_const js 0).trans (imul_zero _)
  rw [cache_pythagoras, z, imul_zero, iadd_zero]

/-- Numerators for a reconstruction shifted by b / n. -/
def shiftedLoss (js : List J) (ts : List T) (x y : T → J → Int) (b : J → Int) :=
  loss js ts (fun t j => size ts * x t j) (fun t j => size ts * y t j + b j)

theorem corrected_residual (x y : T → J → Int) (b : J → Int) (t : T) (j : J) :
    size ts * x t j - (size ts * y t j + b j) =
    centered ts (fun s => x s j - y s j) t + (drift ts x y j - b j) := by
  unfold centered drift
  rw [imul_sub, total_sub]
  open PExpr in
    exact poly_eq_of_norm
      (values [size ts*x t j, size ts*y t j, b j, drift ts x y j])
      (var 0 - (var 1 + var 2)) (var 0 - var 1 - var 3 + (var 3 - var 2)) rfl

theorem correction_penalty (x y : T → J → Int) (b : J → Int) :
    shiftedLoss js ts x y b = loss js ts (centerCache ts x) (centerCache ts y) +
      size ts * energy js (fun j => drift ts x y j - b j) := by
  unfold shiftedLoss
  rw [loss_by_feature, loss_by_feature]
  unfold energy pair
  rw [← total_lmul, ← total_add]
  apply total_congr
  intro j
  change energy ts (fun t => size ts * x t j - (size ts * y t j + b j)) =
    energy ts (fun t => centerCache ts x t j - centerCache ts y t j) +
      size ts * ((drift ts x y j - b j) * (drift ts x y j - b j))
  rw [energy_congr ts (fun t => corrected_residual ts x y b t j), energy_offset]
  exact congrArg (fun z => z + size ts * ((drift ts x y j - b j) * (drift ts x y j - b j)))
    (energy_congr ts (fun t => centered_difference ts (fun s => x s j) (fun s => y s j) t))

theorem drift_correction_exact (x y : T → J → Int) :
    shiftedLoss js ts x y (drift ts x y) = loss js ts (centerCache ts x) (centerCache ts y) := by
  have z : energy js (fun j => drift ts x y j - drift ts x y j) = 0 := by
    rw [energy_congr js (y := fun _ => 0) (fun j => isub_self (drift ts x y j))]
    exact (total_const js 0).trans (imul_zero _)
  rw [correction_penalty, z, imul_zero, iadd_zero]

theorem drift_correction_optimal (x y : T → J → Int) (b : J → Int) :
    shiftedLoss js ts x y (drift ts x y) ≤ shiftedLoss js ts x y b := by
  rw [drift_correction_exact, correction_penalty]
  have h := iadd_le_iadd_af (ile_refl_af (loss js ts (centerCache ts x) (centerCache ts y)))
    (imul_nonneg_af (ile_nonneg_ofNat ts.length) (energy_nonneg js (fun j => drift ts x y j - b j)))
  rw [iadd_zero] at h
  exact h

theorem centered_value_error (x y : T → J → Int) (w : T → Int) (j : J) :
    applyRow ts w (centerCache ts x) j - applyRow ts w (centerCache ts y) j =
      size ts * (applyRow ts w x j - applyRow ts w y j) - total ts w * drift ts x y j := by
  change pair ts w (centered ts (fun t => x t j)) - pair ts w (centered ts (fun t => y t j)) = _
  rw [← pair_sub]
  apply Eq.trans _ (weighted_centered ts w (fun t => x t j - y t j) |>.trans (by
    rw [pair_sub, total_sub]; rfl))
  apply total_congr
  intro t
  exact congrArg (fun z => w t * z)
    (centered_difference ts (fun s => x s j) (fun s => y s j) t).symm

end ExactCert2.MLA
