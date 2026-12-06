namespace W9

abbrev RepoState := Nat -> Int

def StateEq (s t : RepoState) := forall p, s p = t p

abbrev Owns := Nat -> Bool

abbrev Patch := List (Nat × Int)

def Disjoint (a b : Owns) := forall p, Not (a p = true ∧ b p = true)

def AgreeOn (a : Owns) (s t : RepoState) := forall p, a p = true -> s p = t p

def WritesWithin (a : Owns) (ps : Patch) := forall e, e ∈ ps -> a e.1 = true

structure FramedWorker (a : Owns) where
  run : RepoState -> Patch
  reads : forall s t, AgreeOn a s t -> run s = run t
  writes : forall s, WritesWithin a (run s)

structure PackedWorker where
  ownership : Owns
  worker : FramedWorker ownership

def writeState (s : RepoState) (p : Nat) (v : Int) : RepoState :=
  fun q => if q = p then v else s q

def applyPatch (s : RepoState) (ps : Patch) : RepoState :=
  match ps with
  | [] => s
  | e :: rest => applyPatch (writeState s e.1 e.2) rest

theorem stateEq_refl (s : RepoState) : StateEq s s := by
  intro p
  rfl

theorem stateEq_symm {s t : RepoState} (h : StateEq s t) : StateEq t s := by
  intro p
  exact Eq.symm (h p)

theorem stateEq_trans {s t u : RepoState} (hst : StateEq s t) (htu : StateEq t u) : StateEq s u := by
  intro p
  exact Eq.trans (hst p) (htu p)

theorem writeState_same (s : RepoState) (p : Nat) (v : Int) : writeState s p v p = v := by
  unfold writeState
  rw [ite_eq_left rfl]

theorem writeState_outside (s : RepoState) {p q : Nat} (v : Int) (h : q ≠ p) : writeState s p v q = s q := by
  unfold writeState
  rw [ite_eq_right h]

theorem writeState_inside_agree (a : Owns) (s t : RepoState) (p : Nat) (v : Int) (h : AgreeOn a s t) : AgreeOn a (writeState s p v) (writeState t p v) := by
  intro q hq
  unfold writeState
  by_cases hqp : q = p
  · rw [ite_eq_left hqp, ite_eq_left hqp]
  · rw [ite_eq_right hqp, ite_eq_right hqp]
    exact h q hq

theorem writeState_outside_agree_preserved (a : Owns) (s t : RepoState) (p : Nat) (v : Int) (h : AgreeOn a s t) : AgreeOn a (writeState s p v) (writeState t p v) :=
  writeState_inside_agree a s t p v h

theorem writeState_commute_key (s : RepoState) {p q : Nat} (v w : Int) (h : p ≠ q) :
    StateEq (writeState (writeState s p v) q w) (writeState (writeState s q w) p v) := by
  intro r
  unfold writeState
  by_cases hrq : r = q
  · by_cases hrp : r = p
    · have hpq : p = q := Eq.trans (Eq.symm hrp) hrq
      exact False.elim (h hpq)
    · rw [ite_eq_left hrq, ite_eq_right hrp, ite_eq_left hrq]
  · by_cases hrp : r = p
    · rw [ite_eq_right hrq, ite_eq_left hrp, ite_eq_right hrq, ite_eq_left hrp]
    · rw [ite_eq_right hrq, ite_eq_right hrp, ite_eq_right hrq, ite_eq_right hrp]



theorem applyPatch_nil (s : RepoState) : applyPatch s [] = s := rfl

theorem applyPatch_cons (s : RepoState) (e : Nat × Int) (ps : Patch) :
    applyPatch s (e :: ps) = applyPatch (writeState s e.1 e.2) ps := rfl

theorem applyPatch_congr (s t : RepoState) (ps : Patch) (h : StateEq s t) :
    StateEq (applyPatch s ps) (applyPatch t ps) := by
  induction ps generalizing s t with
  | nil => exact h
  | cons e rest ih =>
      apply ih
      intro q
      unfold writeState
      by_cases hqp : q = e.1
      · rw [ite_eq_left hqp, ite_eq_left hqp]
      · rw [ite_eq_right hqp, ite_eq_right hqp]
        exact h q


theorem applyPatch_eq_patch (s : RepoState) (ps qs : Patch) (h : ps = qs) :
    StateEq (applyPatch s ps) (applyPatch s qs) := by
  cases h
  exact stateEq_refl (applyPatch s ps)

theorem applyPatch_state_patch_congruence (s t : RepoState) (ps qs : Patch)
    (hp : ps = qs) (h : StateEq s t) :
    StateEq (applyPatch s ps) (applyPatch t qs) := by
  cases hp
  exact applyPatch_congr s t ps h

theorem applyPatch_nil_eq (s : RepoState) : StateEq (applyPatch s []) s := stateEq_refl s

theorem applyPatch_singleton_at (s : RepoState) (p : Nat) (v : Int) :
    applyPatch s [(p,v)] p = v := by
  exact writeState_same s p v

theorem applyPatch_singleton_outside (s : RepoState) {p q : Nat} (v : Int) (h : q ≠ p) :
    applyPatch s [(p,v)] q = s q := by
  exact writeState_outside s v h

theorem applyPatch_repeat_last (s : RepoState) (p : Nat) (v w : Int) :
    applyPatch s [(p,v),(p,w)] p = w := by
  exact writeState_same (writeState s p v) p w

theorem applyPatch_repeat_zero (s : RepoState) (v w : Int) :
    applyPatch s [(0,v),(0,w)] 0 = w := by
  exact applyPatch_repeat_last s 0 v w

theorem disjoint_not_both {a b : Owns} (h : Disjoint a b) (p : Nat) (ha : a p = true) (hb : b p = true) : False :=
  h p ⟨ha,hb⟩

theorem disjoint_symm {a b : Owns} (h : Disjoint a b) : Disjoint b a := by
  intro p hbba
  exact h p ⟨hbba.2, hbba.1⟩

theorem disjoint_key_ne {a b : Owns} (h : Disjoint a b) {p q : Nat} (ha : a p = true) (hb : b q = true) : p ≠ q := by
  intro hpq
  cases hpq
  exact disjoint_not_both h p ha hb

theorem single_write_patch_commute (a b : Owns) (hdis : Disjoint a b)
    (p : Nat) (v : Int) (hp : a p = true) (s : RepoState) (ps : Patch) (hps : WritesWithin b ps) :
    StateEq (applyPatch (writeState s p v) ps) (writeState (applyPatch s ps) p v) := by
  induction ps generalizing s with
  | nil =>
      intro q
      rfl
  | cons e rest ih =>
      have heb : b e.1 = true := hps e (List.Mem.head rest)
      have hrest : WritesWithin b rest := by
        intro x hx
        exact hps x (List.Mem.tail e hx)
      have hne : p ≠ e.1 := disjoint_key_ne hdis hp heb
      have hw : StateEq (writeState (writeState s p v) e.1 e.2) (writeState (writeState s e.1 e.2) p v) :=
        writeState_commute_key s v e.2 hne
      have hmid : StateEq (applyPatch (writeState (writeState s p v) e.1 e.2) rest)
          (applyPatch (writeState (writeState s e.1 e.2) p v) rest) :=
        applyPatch_congr _ _ _ hw
      have hstep : StateEq (applyPatch (writeState (writeState s e.1 e.2) p v) rest)
          (writeState (applyPatch (writeState s e.1 e.2) rest) p v) :=
        ih (writeState s e.1 e.2) hrest
      exact stateEq_trans hmid hstep

theorem disjoint_patch_commutation (a b : Owns) (hdis : Disjoint a b)
    (s : RepoState) (pa pb : Patch) (ha : WritesWithin a pa) (hb : WritesWithin b pb) :
    StateEq (applyPatch (applyPatch s pa) pb) (applyPatch (applyPatch s pb) pa) := by
  induction pa generalizing s with
  | nil =>
      intro q
      rfl
  | cons e rest ih =>
      have hea : a e.1 = true := ha e (List.Mem.head rest)
      have hresta : WritesWithin a rest := by
        intro x hx
        exact ha x (List.Mem.tail e hx)
      have hmain : StateEq (applyPatch (applyPatch (writeState s e.1 e.2) rest) pb)
          (applyPatch (applyPatch (writeState s e.1 e.2) pb) rest) :=
        ih (writeState s e.1 e.2) hresta
      have hsingle : StateEq (applyPatch (writeState s e.1 e.2) pb)
          (writeState (applyPatch s pb) e.1 e.2) :=
        single_write_patch_commute a b hdis e.1 e.2 hea s pb hb
      have htail : StateEq (applyPatch (applyPatch (writeState s e.1 e.2) pb) rest)
          (applyPatch (writeState (applyPatch s pb) e.1 e.2) rest) :=
        applyPatch_congr _ _ _ hsingle
      exact stateEq_trans hmain htail


theorem agreeOn_refl (a : Owns) (s : RepoState) : AgreeOn a s s := by
  intro p hp
  rfl

theorem agreeOn_symm {a : Owns} {s t : RepoState} (h : AgreeOn a s t) : AgreeOn a t s := by
  intro p hp
  exact Eq.symm (h p hp)

theorem agreeOn_trans {a : Owns} {s t u : RepoState} (hst : AgreeOn a s t) (htu : AgreeOn a t u) : AgreeOn a s u := by
  intro p hp
  exact Eq.trans (hst p hp) (htu p hp)

theorem stateEq_agreeOn (a : Owns) {s t : RepoState} (h : StateEq s t) : AgreeOn a s t := by
  intro p hp
  exact h p

theorem worker_read_congruence (a : Owns) (w : FramedWorker a) {s t : RepoState} (h : AgreeOn a s t) : w.run s = w.run t :=
  w.reads s t h

theorem worker_state_congruence (a : Owns) (w : FramedWorker a) {s t : RepoState} (h : StateEq s t) : w.run s = w.run t :=
  w.reads s t (stateEq_agreeOn a h)

theorem applyPatch_same_inside_agree (a : Owns) (ps : Patch) (s t : RepoState) (p : Nat)
    (hp : a p = true) (h : AgreeOn a s t) :
    applyPatch s ps p = applyPatch t ps p := by
  induction ps generalizing s t with
  | nil => exact h p hp
  | cons e rest ih =>
      exact ih (writeState s e.1 e.2) (writeState t e.1 e.2)
        (writeState_inside_agree a s t e.1 e.2 h)

theorem applyPatch_outside_owned_key (a : Owns) (s : RepoState) (ps : Patch) (p : Nat)
    (hp : a p = false) (hw : WritesWithin a ps) :
    applyPatch s ps p = s p := by
  induction ps generalizing s with
  | nil => rfl
  | cons e rest ih =>
      have he : a e.1 = true := hw e (List.Mem.head rest)
      have hrest : WritesWithin a rest := by
        intro x hx
        exact hw x (List.Mem.tail e hx)
      have hne : p ≠ e.1 := by
        intro hpe
        cases hpe
        have htf : true = false := Eq.trans (Eq.symm he) hp
        exact Bool.noConfusion htf
      have htail : applyPatch (writeState s e.1 e.2) rest p = writeState s e.1 e.2 p :=
        ih (writeState s e.1 e.2) hrest
      exact Eq.trans htail (writeState_outside s e.2 hne)

theorem worker_outside_unchanged (a : Owns) (w : FramedWorker a) (s : RepoState) (p : Nat)
    (hp : a p = false) : applyPatch s (w.run s) p = s p :=
  applyPatch_outside_owned_key a s (w.run s) p hp (w.writes s)

theorem dynamic_worker_commutation (a b : Owns) (hdis : Disjoint a b)
    (wa : FramedWorker a) (wb : FramedWorker b) (s : RepoState) :
    StateEq (applyPatch (applyPatch s (wa.run s)) (wb.run s))
      (applyPatch (applyPatch s (wb.run s)) (wa.run s)) :=
  disjoint_patch_commutation a b hdis s (wa.run s) (wb.run s) (wa.writes s) (wb.writes s)

abbrev VecState := List Int

def vecWrite (xs : VecState) (p : Nat) (v : Int) : VecState :=
  match xs, p with
  | [], _ => []
  | _ :: xs, 0 => v :: xs
  | x :: xs, p + 1 => x :: vecWrite xs p v

def vecAt (xs : VecState) (p : Nat) : Option Int :=
  match xs, p with
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, p + 1 => vecAt xs p

def applyVecPatch (xs : VecState) (ps : Patch) : VecState :=
  match ps with
  | [] => xs
  | e :: rest => applyVecPatch (vecWrite xs e.1 e.2) rest

def tabulate (f : Nat -> Int) : Nat -> VecState
  | 0 => []
  | n + 1 => f 0 :: tabulate (fun i => f (i + 1)) n

theorem vecWrite_nil (p : Nat) (v : Int) : vecWrite [] p v = [] := by
  cases p <;> rfl

theorem vecAt_nil (p : Nat) : vecAt ([] : VecState) p = none := by
  cases p <;> rfl

theorem vecWrite_zero (x : Int) (xs : VecState) (v : Int) : vecWrite (x :: xs) 0 v = v :: xs := rfl

theorem vecWrite_succ (x : Int) (xs : VecState) (p : Nat) (v : Int) :
    vecWrite (x :: xs) (p + 1) v = x :: vecWrite xs p v := rfl

theorem vecWrite_commute_key (xs : VecState) (p q : Nat) (v w : Int) (h : p ≠ q) :
    vecWrite (vecWrite xs p v) q w = vecWrite (vecWrite xs q w) p v := by
  induction xs generalizing p q with
  | nil => rfl
  | cons x xs ih =>
      cases p with
      | zero =>
          cases q with
          | zero => exact False.elim (h rfl)
          | succ q => rfl
      | succ p =>
          cases q with
          | zero => rfl
          | succ q =>
              have hpq : p ≠ q := by
                intro hpqeq
                exact h (congrArg Nat.succ hpqeq)
              exact congrArg (fun tail => x :: tail) (ih p q hpq)

theorem vec_two_write_structural_commutation (xs : VecState) (p q : Nat) (v w : Int) (h : p ≠ q) :
    applyVecPatch (applyVecPatch xs [(p,v)]) [(q,w)] =
      applyVecPatch (applyVecPatch xs [(q,w)]) [(p,v)] :=
  vecWrite_commute_key xs p q v w h

theorem vec_two_write_pointwise_commutation (xs : VecState) (p q i : Nat) (v w : Int) (h : p ≠ q) :
    vecAt (applyVecPatch (applyVecPatch xs [(p,v)]) [(q,w)]) i =
      vecAt (applyVecPatch (applyVecPatch xs [(q,w)]) [(p,v)]) i :=
  congrArg (fun ys => vecAt ys i) (vec_two_write_structural_commutation xs p q v w h)

theorem tabulate_zero (f : Nat -> Int) : tabulate f 0 = [] := rfl

theorem tabulate_succ (f : Nat -> Int) (n : Nat) :
    tabulate f (n + 1) = f 0 :: tabulate (fun i => f (i + 1)) n := rfl

theorem tabulate_length (f : Nat -> Int) (n : Nat) : (tabulate f n).length = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (fun i => f (i + 1)))

theorem vecAt_tabulate_lt (f : Nat -> Int) (n i : Nat) (h : i < n) :
    vecAt (tabulate f n) i = some (f i) := by
  induction n generalizing i f with
  | zero => exact False.elim (Nat.not_lt_zero i h)
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i =>
          exact ih (fun j => f (j + 1)) i ((Nat.succ_lt_succ_iff).mp h)


inductive ListPerm {α : Type} : List α -> List α -> Prop where
  | nil : ListPerm [] []
  | cons (x : α) {xs ys : List α} : ListPerm xs ys -> ListPerm (x :: xs) (x :: ys)
  | swap (x y : α) (xs : List α) : ListPerm (x :: y :: xs) (y :: x :: xs)
  | trans {xs ys zs : List α} : ListPerm xs ys -> ListPerm ys zs -> ListPerm xs zs

theorem listPerm_refl {α : Type} (xs : List α) : ListPerm xs xs := by
  induction xs with
  | nil => exact ListPerm.nil
  | cons x xs ih => exact ListPerm.cons x ih

theorem listPerm_symm {α : Type} {xs ys : List α} (h : ListPerm xs ys) : ListPerm ys xs := by
  induction h with
  | nil => exact ListPerm.nil
  | cons x hp ih => exact ListPerm.cons x ih
  | swap x y xs => exact ListPerm.swap y x xs
  | trans hxy hyz ihxy ihyz => exact ListPerm.trans ihyz ihxy

theorem listPerm_mem_forward {α : Type} {xs ys : List α} (hp : ListPerm xs ys) {z : α} :
    z ∈ xs -> z ∈ ys := by
  induction hp with
  | nil =>
      intro hz
      exact hz
  | cons x hp ih =>
      intro hz
      cases hz with
      | head as => exact List.Mem.head _
      | tail b hztail => exact List.Mem.tail x (ih hztail)
  | swap x y xs =>
      intro hz
      cases hz with
      | head as => exact List.Mem.tail y (List.Mem.head _)
      | tail b hz1 =>
          cases hz1 with
          | head as => exact List.Mem.head _
          | tail c hz2 => exact List.Mem.tail y (List.Mem.tail x hz2)
  | trans hxy hyz ihx ihy =>
      intro hz
      exact ihy (ihx hz)

theorem listPerm_mem_backward {α : Type} {xs ys : List α} (hp : ListPerm xs ys) {z : α} :
    z ∈ ys -> z ∈ xs :=
  listPerm_mem_forward (listPerm_symm hp)

theorem listPerm_mem_iff_forward_backward {α : Type} {xs ys : List α} (hp : ListPerm xs ys) {z : α} :
    (z ∈ xs -> z ∈ ys) ∧ (z ∈ ys -> z ∈ xs) :=
  ⟨listPerm_mem_forward hp, listPerm_mem_backward hp⟩

def HeadDisjoint (w : PackedWorker) (ws : List PackedWorker) :=
  forall z, z ∈ ws -> Disjoint w.ownership z.ownership

def WaveDisjoint : List PackedWorker -> Prop
  | [] => True
  | w :: ws => HeadDisjoint w ws ∧ WaveDisjoint ws

theorem headDisjoint_perm {w : PackedWorker} {xs ys : List PackedWorker}
    (hp : ListPerm xs ys) (hd : HeadDisjoint w xs) : HeadDisjoint w ys := by
  intro z hz
  exact hd z (listPerm_mem_backward hp hz)

theorem waveDisjoint_nil : WaveDisjoint [] := True.intro

theorem waveDisjoint_perm {xs ys : List PackedWorker} (hp : ListPerm xs ys) :
    WaveDisjoint xs -> WaveDisjoint ys := by
  induction hp with
  | nil =>
      intro h
      exact h
  | cons x hp ih =>
      intro h
      exact ⟨headDisjoint_perm hp h.1, ih h.2⟩
  | swap x y xs =>
      intro h
      have hxy : Disjoint x.ownership y.ownership := h.1 y (List.Mem.head xs)
      have hytail : HeadDisjoint y xs := h.2.1
      have hxtail : HeadDisjoint x xs := by
        intro z hz
        exact h.1 z (List.Mem.tail y hz)
      have htail : WaveDisjoint xs := h.2.2
      have hycons : HeadDisjoint y (x :: xs) := by
        intro z hz
        cases hz with
        | head as => exact disjoint_symm hxy
        | tail c hzt => exact hytail z hzt
      have hxwave : WaveDisjoint (x :: xs) := ⟨hxtail, htail⟩
      exact ⟨hycons, hxwave⟩
  | trans hxy hyz ihxy ihyz =>
      intro h
      exact ihyz (ihxy h)

def waveFrom (origin : RepoState) (ws : List PackedWorker) (st : RepoState) : RepoState :=
  match ws with
  | [] => st
  | w :: rest => waveFrom origin rest (applyPatch st (w.worker.run origin))

def wave (ws : List PackedWorker) (S : RepoState) : RepoState := waveFrom S ws S

theorem waveFrom_nil (origin st : RepoState) : waveFrom origin [] st = st := rfl

theorem waveFrom_cons (origin st : RepoState) (w : PackedWorker) (ws : List PackedWorker) :
    waveFrom origin (w :: ws) st = waveFrom origin ws (applyPatch st (w.worker.run origin)) := rfl

theorem wave_nil (S : RepoState) : wave [] S = S := rfl

theorem wave_cons (S : RepoState) (w : PackedWorker) (ws : List PackedWorker) :
    wave (w :: ws) S = waveFrom S ws (applyPatch S (w.worker.run S)) := rfl

theorem waveFrom_state_congruence (origin : RepoState) (ws : List PackedWorker) {st tt : RepoState}
    (h : StateEq st tt) : StateEq (waveFrom origin ws st) (waveFrom origin ws tt) := by
  induction ws generalizing st tt with
  | nil => exact h
  | cons w rest ih =>
      exact ih (applyPatch_congr st tt (w.worker.run origin) h)

theorem waveFrom_origins_state_congruence (ws : List PackedWorker) {os ot st tt : RepoState}
    (ho : StateEq os ot) (h : StateEq st tt) :
    StateEq (waveFrom os ws st) (waveFrom ot ws tt) := by
  induction ws generalizing st tt with
  | nil => exact h
  | cons w rest ih =>
      have hr : w.worker.run os = w.worker.run ot := worker_state_congruence w.ownership w.worker ho
      exact ih (applyPatch_state_patch_congruence st tt (w.worker.run os) (w.worker.run ot) hr h)

theorem wave_state_congruence (ws : List PackedWorker) {S T : RepoState} (h : StateEq S T) :
    StateEq (wave ws S) (wave ws T) :=
  waveFrom_origins_state_congruence ws h h

theorem waveFrom_permutation (origin : RepoState) {xs ys : List PackedWorker}
    (hp : ListPerm xs ys) (hd : WaveDisjoint xs) (st : RepoState) :
    StateEq (waveFrom origin xs st) (waveFrom origin ys st) := by
  induction hp generalizing st with
  | nil => exact stateEq_refl st
  | cons x hp ih =>
      exact ih hd.2 (applyPatch st (x.worker.run origin))
  | swap x y xs =>
      have hxy : Disjoint x.ownership y.ownership := hd.1 y (List.Mem.head xs)
      have hcomm : StateEq
          (applyPatch (applyPatch st (x.worker.run origin)) (y.worker.run origin))
          (applyPatch (applyPatch st (y.worker.run origin)) (x.worker.run origin)) :=
        disjoint_patch_commutation x.ownership y.ownership hxy st
          (x.worker.run origin) (y.worker.run origin)
          (x.worker.writes origin) (y.worker.writes origin)
      exact waveFrom_state_congruence origin xs hcomm
  | trans hxy hyz ihx ihy =>
      have hdy : WaveDisjoint _ := waveDisjoint_perm hxy hd
      exact stateEq_trans (ihx hd st) (ihy hdy st)

theorem wave_permutation (S : RepoState) (xs ys : List PackedWorker)
    (hp : ListPerm xs ys) (hd : WaveDisjoint xs) :
    StateEq (wave xs S) (wave ys S) :=
  waveFrom_permutation S hp hd S

theorem wave_permutation_swap (S : RepoState) (x y : PackedWorker) (xs : List PackedWorker)
    (hd : WaveDisjoint (x :: y :: xs)) :
    StateEq (wave (x :: y :: xs) S) (wave (y :: x :: xs) S) :=
  wave_permutation S _ _ (ListPerm.swap x y xs) hd

def execWorker {a : Owns} (w : FramedWorker a) (s : RepoState) : RepoState := applyPatch s (w.run s)

def execWave : List PackedWorker -> RepoState -> RepoState
  | [], s => s
  | w :: rest, s => execWave rest (execWorker w.worker s)

theorem disjoint_agreeOn_after_patch {a b : Owns} {ps : Patch} (s : RepoState)
    (hd : Disjoint a b) (hw : WritesWithin a ps) : AgreeOn b s (applyPatch s ps) := by
  intro q hq
  cases ha : a q with
  | false => exact (applyPatch_outside_owned_key a s ps q ha hw).symm
  | true => exact False.elim (hd q ⟨ha, hq⟩)

theorem execWorker_state_congruence {a : Owns} (w : FramedWorker a) {s t : RepoState}
    (h : StateEq s t) : StateEq (execWorker w s) (execWorker w t) :=
  applyPatch_state_patch_congruence s t _ _ (worker_state_congruence a w h) h

theorem framed_worker_sequential_commutation {a b : Owns} (wa : FramedWorker a) (wb : FramedWorker b)
    (s : RepoState) (hd : Disjoint a b) : StateEq (execWorker wb (execWorker wa s))
      (execWorker wa (execWorker wb s)) := by
  have hb := wb.reads s _ (disjoint_agreeOn_after_patch s hd (wa.writes s))
  have ha := wa.reads s _ (disjoint_agreeOn_after_patch s (disjoint_symm hd) (wb.writes s))
  unfold execWorker
  rw [← hb, ← ha]
  exact dynamic_worker_commutation a b hd wa wb s

theorem execWave_state_congruence (ws : List PackedWorker) {s t : RepoState} (h : StateEq s t) :
    StateEq (execWave ws s) (execWave ws t) := by
  induction ws generalizing s t with
  | nil => exact h
  | cons w rest ih => exact ih (execWorker_state_congruence w.worker h)

theorem execWave_permutation {xs ys : List PackedWorker} (s : RepoState) (hp : ListPerm xs ys)
    (hd : WaveDisjoint xs) : StateEq (execWave xs s) (execWave ys s) := by
  induction hp generalizing s with
  | nil => exact stateEq_refl s
  | cons x hp ih => exact ih (execWorker x.worker s) hd.2
  | swap x y tail => exact execWave_state_congruence tail (framed_worker_sequential_commutation x.worker y.worker s (hd.1 y (List.Mem.head tail)))
  | trans hxy hyz ihx ihy => exact stateEq_trans (ihx s hd) (ihy s (waveDisjoint_perm hxy hd))




def isPrefix : List Nat -> List Nat -> Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x = y then isPrefix xs ys else false

def prefixOverlap (p q : List Nat) : Bool := isPrefix p q || isPrefix q p

theorem isPrefix_nil (q : List Nat) : isPrefix [] q = true := by
  cases q <;> rfl

theorem isPrefix_refl (p : List Nat) : isPrefix p p = true := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
      rw [isPrefix.eq_3, ite_eq_left rfl]
      exact ih

theorem common_extension_comparable : forall p q r : List Nat,
    isPrefix p r = true -> isPrefix q r = true -> prefixOverlap p q = true := by
  intro p
  induction p with
  | nil =>
      intro q r hp hq
      rfl
  | cons x xs ihp =>
      intro q r hp hq
      cases q with
      | nil => rfl
      | cons y ys =>
          cases r with
          | nil =>
              rw [isPrefix.eq_2] at hp
              exact Bool.noConfusion hp
          | cons z zs =>
              rw [isPrefix.eq_3] at hp
              rw [isPrefix.eq_3] at hq
              by_cases hxz : x = z
              · rw [ite_eq_left hxz] at hp
                by_cases hyz : y = z
                · rw [ite_eq_left hyz] at hq
                  have hxy : x = y := Eq.trans hxz (Eq.symm hyz)
                  have htail : prefixOverlap xs ys = true := ihp ys zs hp hq
                  rw [prefixOverlap, isPrefix.eq_3, ite_eq_left hxy]
                  rw [prefixOverlap] at htail
                  rw [isPrefix.eq_3, ite_eq_left (Eq.symm hxy)]
                  exact htail
                · rw [ite_eq_right hyz] at hq
                  exact Bool.noConfusion hq
              · rw [ite_eq_right hxz] at hp
                exact Bool.noConfusion hp

theorem nonoverlap_exclusive (p q x : List Nat) (h : prefixOverlap p q = false) :
    Not (isPrefix p x = true ∧ isPrefix q x = true) := by
  intro hboth
  have hc : prefixOverlap p q = true := common_extension_comparable p q x hboth.1 hboth.2
  rw [h] at hc
  exact Bool.noConfusion hc

theorem overlap_has_common_extension (p q : List Nat) (h : prefixOverlap p q = true) :
    Exists fun r => isPrefix p r = true ∧ isPrefix q r = true := by
  rw [prefixOverlap] at h
  cases hpq : isPrefix p q
  · rw [hpq] at h
    exact ⟨p, isPrefix_refl p, h⟩
  · exact ⟨q, hpq, isPrefix_refl q⟩

theorem prefixOverlap_comm (p q : List Nat) : prefixOverlap p q = prefixOverlap q p := by
  rw [prefixOverlap, prefixOverlap, Bool.or_comm]

theorem overlap_false_no_self_extension (p q x : List Nat) (h : prefixOverlap p q = false)
    (hp : isPrefix p x = true) (hq : isPrefix q x = true) : False :=
  nonoverlap_exclusive p q x h ⟨hp,hq⟩


def constWorker (a : Owns) (key : Nat) (v : Int) (hk : a key = true) : FramedWorker a where
  run := fun _ => [(key,v)]
  reads := by
    intro s t h
    rfl
  writes := by
    intro s e he
    cases he with
    | head as => exact hk
    | tail b ht => cases ht

def ownsKey (key : Nat) : Owns := fun p => if p = key then true else false

theorem ownsKey_same (key : Nat) : ownsKey key key = true := by
  unfold ownsKey
  rw [ite_eq_left rfl]

theorem constWorker_run (a : Owns) (key : Nat) (v : Int) (hk : a key = true) (s : RepoState) :
    (constWorker a key v hk).run s = [(key,v)] := rfl

theorem constWorker_write_key (a : Owns) (key : Nat) (v : Int) (hk : a key = true) (s : RepoState) :
    applyPatch s ((constWorker a key v hk).run s) key = v :=
  applyPatch_singleton_at s key v

theorem constant_write_collision (a b : Owns) (key : Nat) (v1 v2 : Int)
    (ha : a key = true) (hb : b key = true) (hv : v1 ≠ v2) (s : RepoState) :
    (constWorker a key v1 ha).run s = [(key,v1)] ∧
    (constWorker b key v2 hb).run s = [(key,v2)] ∧
    applyPatch s [(key,v1)] key = v1 ∧
    applyPatch s [(key,v2)] key = v2 ∧
    Not (StateEq (applyPatch s [(key,v1)]) (applyPatch s [(key,v2)])) := by
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · exact applyPatch_singleton_at s key v1
  constructor
  · exact applyPatch_singleton_at s key v2
  intro hst
  have hkey : v1 = v2 := by
    exact Eq.trans (Eq.symm (applyPatch_singleton_at s key v1))
      (Eq.trans (hst key) (applyPatch_singleton_at s key v2))
  exact hv hkey

theorem overlap_sequential_order_collision (a b : Owns) (key : Nat) (v1 v2 : Int)
    (ha : a key = true) (hb : b key = true) (hv : v1 ≠ v2) (s : RepoState) :
    let wa := constWorker a key v1 ha
    let wb := constWorker b key v2 hb
    execWorker wb (execWorker wa s) key = v2 ∧ execWorker wa (execWorker wb s) key = v1 ∧
      Not (StateEq (execWorker wb (execWorker wa s)) (execWorker wa (execWorker wb s))) := by
  intro wa wb
  have hab : execWorker wb (execWorker wa s) key = v2 := constWorker_write_key b key v2 hb _
  have hba : execWorker wa (execWorker wb s) key = v1 := constWorker_write_key a key v1 ha _
  exact ⟨hab, hba, fun h => hv (hba.symm.trans ((h key).symm.trans hab))⟩

theorem constant_collision_zero_one (s : RepoState) :
    Not (StateEq (applyPatch s [(0,(0 : Int))]) (applyPatch s [(0,(1 : Int))])) := by
  have h := constant_write_collision (ownsKey 0) (ownsKey 0) 0 0 1
    (ownsKey_same 0) (ownsKey_same 0) (by decide) s
  exact h.2.2.2.2

theorem constant_collision_zero_two (s : RepoState) :
    Not (StateEq (applyPatch s [(0,(0 : Int))]) (applyPatch s [(0,(2 : Int))])) := by
  have h := constant_write_collision (ownsKey 0) (ownsKey 0) 0 0 2
    (ownsKey_same 0) (ownsKey_same 0) (by decide) s
  exact h.2.2.2.2


def memNatB (x : Nat) : List Nat -> Bool
  | [] => false
  | y :: ys => if x = y then true else memNatB x ys

def dedupNat : List Nat -> List Nat
  | [] => []
  | y :: ys => if memNatB y ys then dedupNat ys else y :: dedupNat ys

inductive NoDupNat : List Nat -> Prop where
  | nil : NoDupNat []
  | cons (x : Nat) (xs : List Nat) : Not (x ∈ xs) -> NoDupNat xs -> NoDupNat (x :: xs)

theorem memNatB_iff_mem (x : Nat) (xs : List Nat) : memNatB x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil =>
      constructor
      · intro h
        exact Bool.noConfusion h
      · intro h
        cases h
  | cons y ys ih =>
      by_cases hxy : x = y
      · rw [memNatB.eq_2, ite_eq_left hxy]
        constructor
        · intro htrue
          cases hxy
          exact List.Mem.head ys
        · intro hmem
          rfl
      · rw [memNatB.eq_2, ite_eq_right hxy]
        constructor
        · intro hb
          exact List.Mem.tail y (ih.1 hb)
        · intro hmem
          cases hmem with
          | head as => exact False.elim (hxy rfl)
          | tail b htail => exact ih.2 htail

theorem dedupNat_mem_forward (x : Nat) (xs : List Nat) : x ∈ dedupNat xs -> x ∈ xs := by
  induction xs with
  | nil =>
      intro h
      exact h
  | cons y ys ih =>
      intro h
      by_cases hy : memNatB y ys = true
      · rw [dedupNat.eq_2, ite_eq_left hy] at h
        exact List.Mem.tail y (ih h)
      · rw [dedupNat.eq_2, ite_eq_right hy] at h
        cases h with
        | head as => exact List.Mem.head ys
        | tail b htail => exact List.Mem.tail y (ih htail)

theorem dedupNat_mem_backward (x : Nat) (xs : List Nat) : x ∈ xs -> x ∈ dedupNat xs := by
  induction xs with
  | nil =>
      intro h
      exact h
  | cons y ys ih =>
      intro h
      by_cases hy : memNatB y ys = true
      · rw [dedupNat.eq_2, ite_eq_left hy]
        cases h with
        | head as =>
            have hyx : x ∈ ys := (memNatB_iff_mem x ys).1 hy
            exact ih hyx
        | tail b htail => exact ih htail
      · rw [dedupNat.eq_2, ite_eq_right hy]
        cases h with
        | head as => exact List.Mem.head (dedupNat ys)
        | tail b htail => exact List.Mem.tail y (ih htail)

theorem dedupNat_mem_iff (x : Nat) (xs : List Nat) : x ∈ dedupNat xs ↔ x ∈ xs :=
  ⟨dedupNat_mem_forward x xs, dedupNat_mem_backward x xs⟩

theorem dedupNat_noDup (xs : List Nat) : NoDupNat (dedupNat xs) := by
  induction xs with
  | nil => exact NoDupNat.nil
  | cons y ys ih =>
      by_cases hy : memNatB y ys = true
      · rw [dedupNat.eq_2, ite_eq_left hy]
        exact ih
      · rw [dedupNat.eq_2, ite_eq_right hy]
        apply NoDupNat.cons y (dedupNat ys)
        · intro hyd
          have hyorig : y ∈ ys := dedupNat_mem_forward y ys hyd
          have hb : memNatB y ys = true := (memNatB_iff_mem y ys).2 hyorig
          exact hy hb
        · exact ih


structure PlanNode where
  id : Nat
  active : Bool
  needs : List Nat
  ownedPaths : List (List Nat)

def allBool (f : α -> Bool) : List α -> Bool
  | [] => true
  | x :: xs => f x && allBool f xs

def filterBool (f : α -> Bool) : List α -> List α
  | [] => []
  | x :: xs => if f x then x :: filterBool f xs else filterBool f xs

def needsReady (done : List Nat) (needs : List Nat) : Bool :=
  allBool (fun n => memNatB n done) needs

def nodeReady (done : List Nat) (n : PlanNode) : Bool :=
  n.active && !memNatB n.id done && needsReady done n.needs

def nodesFinished (nodes : List PlanNode) (done : List Nat) : Bool :=
  allBool (fun n => !n.active || memNatB n.id done) nodes

def addNodeIds (ready : List PlanNode) (done : List Nat) : List Nat :=
  match ready with
  | [] => done
  | n :: rest => addNodeIds rest (n.id :: done)

def kahnLoop : Nat -> List PlanNode -> List Nat -> Bool
  | 0, nodes, done => nodesFinished nodes done
  | fuel + 1, nodes, done =>
      if nodesFinished nodes done then
        true
      else
        match filterBool (nodeReady done) nodes with
        | [] => false
        | first :: rest => kahnLoop fuel nodes (addNodeIds (first :: rest) done)

def naiveValid (nodes : List PlanNode) : Bool :=
  kahnLoop (nodes.length + 1) nodes []

def dupFreeNatB : List Nat -> Bool
  | [] => true
  | x :: xs => !memNatB x xs && dupFreeNatB xs

def nodesNeedsClean (nodes : List PlanNode) : Bool :=
  allBool (fun n => !n.active || dupFreeNatB n.needs) nodes

def pathsNonOverlap (ps qs : List (List Nat)) : Bool :=
  allBool (fun p => allBool (fun q => !prefixOverlap p q) qs) ps

def nodePairNonOverlap (a b : PlanNode) : Bool :=
  if a.active && b.active then pathsNonOverlap a.ownedPaths b.ownedPaths else true

def nodePairsWith (a : PlanNode) : List PlanNode -> Bool
  | [] => true
  | b :: rest => nodePairNonOverlap a b && nodePairsWith a rest

def nodesPairwiseNonOverlap : List PlanNode -> Bool
  | [] => true
  | a :: rest => nodePairsWith a rest && nodesPairwiseNonOverlap rest

def guardedValid (nodes : List PlanNode) : Bool :=
  naiveValid nodes && nodesNeedsClean nodes && nodesPairwiseNonOverlap nodes

def pathKey : List Nat -> Nat
  | [] => 0
  | x :: _ => x

def witnessNode0 : PlanNode := { id := 0, active := true, needs := [], ownedPaths := [[0]] }

def witnessNode1 : PlanNode := { id := 1, active := true, needs := [0,0], ownedPaths := [[0]] }

def witnessPlan : List PlanNode := [witnessNode0, witnessNode1]

def zeroState : RepoState := fun _ => 0

theorem witness_naive_success_guarded_failure_collision :
    naiveValid witnessPlan = true ∧
    guardedValid witnessPlan = false ∧
    dupFreeNatB witnessNode1.needs = false ∧
    prefixOverlap [0] [0] = true ∧
    pathKey [0] = 0 ∧
    Not (StateEq (applyPatch zeroState [(0,(0 : Int))]) (applyPatch zeroState [(0,(1 : Int))])) := by
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  constructor
  · rfl
  · exact constant_collision_zero_one zeroState

theorem dedup_witness_needs_collision_detection :
    dedupNat witnessNode1.needs = [0] ∧ dupFreeNatB witnessNode1.needs = false := by
  constructor
  · decide
  · decide


abbrev Edge := Nat × Nat

def HasTopoRank (es : List Edge) (r : Nat -> Nat) := forall e, e ∈ es -> r e.1 < r e.2

inductive PathPlus (es : List Edge) : Nat -> Nat -> Prop where
  | edge {u v : Nat} : (u,v) ∈ es -> PathPlus es u v
  | snoc {u v w : Nat} : PathPlus es u v -> (v,w) ∈ es -> PathPlus es u w

inductive Steps (es : List Edge) : List Nat -> Nat -> Nat -> Nat -> Prop where
  | zero (u : Nat) : Steps es [u] 0 u u
  | snoc {u v w : Nat} {vs : List Nat} {k : Nat} :
      Steps es vs k u v -> (v,w) ∈ es -> Steps es (w :: vs) (k + 1) u w

theorem pathPlus_rank_strict (es : List Edge) (r : Nat -> Nat) (hr : HasTopoRank es r)
    {u v : Nat} (h : PathPlus es u v) : r u < r v := by
  induction h with
  | edge he => exact hr _ he
  | snoc hp he ih => exact Nat.lt_trans ih (hr _ he)

theorem pathPlus_irreflexive_of_rank (es : List Edge) (r : Nat -> Nat) (hr : HasTopoRank es r)
    {u : Nat} (h : PathPlus es u u) : False :=
  Nat.lt_irrefl (r u) (pathPlus_rank_strict es r hr h)

def cycle3 : List Edge := [(0,1),(1,2),(2,0)]

theorem cycle3_has_no_topo_rank : Not (Exists fun r => HasTopoRank cycle3 r) := by
  intro hex
  cases hex with
  | intro r hr =>
      have h01 : r 0 < r 1 := hr (0,1) (List.Mem.head _)
      have h12 : r 1 < r 2 := hr (1,2) (List.Mem.tail (0,1) (List.Mem.head _))
      have h20 : r 2 < r 0 := hr (2,0) (List.Mem.tail (0,1) (List.Mem.tail (1,2) (List.Mem.head _)))
      exact Nat.lt_irrefl (r 0) (Nat.lt_trans (Nat.lt_trans h01 h12) h20)

theorem steps_edge_bound (es : List Edge) (phase : Nat -> Nat)
    (hnoskip : forall a b, (a,b) ∈ es -> phase b <= phase a + 1)
    {vs : List Nat} {k u v : Nat} (h : Steps es vs k u v) :
    phase v <= phase u + k := by
  induction h with
  | zero u => exact Nat.le_refl (phase u)
  | snoc hp he ih =>
      rename_i u v w vs k
      have h1 : phase w <= phase v + 1 := hnoskip v w he
      have h2 : phase v + 1 <= (phase u + k) + 1 := Nat.add_le_add_right ih 1
      have hle : phase w <= (phase u + k) + 1 := Nat.le_trans h1 h2
      rw [Nat.add_assoc] at hle
      exact hle

theorem steps_end_mem (es : List Edge) {vs : List Nat} {k u v : Nat}
    (h : Steps es vs k u v) : v ∈ vs := by
  induction h with
  | zero u => exact List.Mem.head []
  | snoc hp he ih => exact List.Mem.head _

def jumpPhase : Nat -> Nat
  | 0 => 0
  | 1 => 2
  | _ => 0

theorem phase_zero_two_violation : Not (jumpPhase 1 <= jumpPhase 0 + 1) := by
  decide


theorem steps_discrete_ivt (es : List Edge) (phase : Nat -> Nat)
    (hnoskip : forall a b, (a,b) ∈ es -> phase b <= phase a + 1)
    {vs : List Nat} {k u v q : Nat} (h : Steps es vs k u v) :
    phase u < q -> q < phase v -> Exists fun x => x ∈ vs ∧ phase x = q := by
  induction h with
  | zero u =>
      intro hlt hgt
      exact False.elim (Nat.lt_irrefl (phase u) (Nat.lt_trans hlt hgt))
  | snoc hp he ih =>
      rename_i u v w vs k
      intro hstart hend
      cases Nat.lt_trichotomy q (phase v) with
      | inl hbefore =>
          have hex := ih hstart hbefore
          cases hex with
          | intro x hx => exact ⟨x, List.Mem.tail w hx.1, hx.2⟩
      | inr hrest =>
          cases hrest with
          | inl heq =>
              have hvprev : v ∈ vs := steps_end_mem es hp
              exact ⟨v, List.Mem.tail w hvprev, Eq.symm heq⟩
          | inr hafter =>
              have hedge : phase w <= phase v + 1 := hnoskip v w he
              have hnear : q < phase v + 1 := Nat.lt_of_lt_of_le hend hedge
              have hqle : q <= phase v := Nat.le_of_lt_succ hnear
              exact False.elim (Nat.not_lt_of_ge hqle hafter)


theorem pathPlus_trans (es : List Edge) {x y z : Nat}
    (hxy : PathPlus es x y) (hyz : PathPlus es y z) : PathPlus es x z := by
  induction hyz with
  | edge he => exact PathPlus.snoc hxy he
  | snoc hp he ih => exact PathPlus.snoc ih he

theorem pathPlus_mono (e : Edge) (es : List Edge) {x y : Nat}
    (h : PathPlus es x y) : PathPlus (e :: es) x y := by
  induction h with
  | edge he => exact PathPlus.edge (List.Mem.tail e he)
  | snoc hp he ih => exact PathPlus.snoc ih (List.Mem.tail e he)

theorem steps_positive_pathPlus (es : List Edge) {vs : List Nat} {k u v : Nat}
    (h : Steps es vs k u v) (hk : k ≠ 0) : PathPlus es u v := by
  induction h with
  | zero u => exact False.elim (hk rfl)
  | snoc hp he ih =>
      rename_i u v w vs kprev
      cases kprev with
      | zero =>
          cases hp with
          | zero u => exact PathPlus.edge he
      | succ kp =>
          have hpos : kp + 1 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_succ kp)
          exact PathPlus.snoc (ih hpos) he

theorem edge_closure_substitution (u v : Nat) (rest : List Edge) (vs : List Nat) (k : Nat)
    (hs : Steps rest vs (k + 2) u v) :
    forall x y, PathPlus ((u,v) :: rest) x y ↔ PathPlus rest x y := by
  have huv : PathPlus rest u v :=
    steps_positive_pathPlus rest hs (Nat.ne_of_gt (Nat.zero_lt_succ (k + 1)))
  intro x y
  constructor
  · intro hbig
    induction hbig with
    | edge he =>
        cases he with
        | head as => exact huv
        | tail a htail => exact PathPlus.edge htail
    | snoc hp he ih =>
        cases he with
        | head as => exact pathPlus_trans rest ih huv
        | tail a htail => exact PathPlus.snoc ih htail
  · intro hrest
    exact pathPlus_mono (u,v) rest hrest


inductive Ctrl where
  | running
  | paused
deriving DecidableEq

def mergeCtrl (a b : Ctrl) : Ctrl :=
  match a, b with
  | .paused, _ => .paused
  | _, .paused => .paused
  | .running, .running => .running

def ctrlFold : List Ctrl -> Ctrl
  | [] => .running
  | c :: rest => mergeCtrl c (ctrlFold rest)

def resumeAt (pauseEpoch incoming : Nat) : Ctrl :=
  if pauseEpoch < incoming then .running else .paused

theorem ctrl_merge_algebra :
    (forall a b, mergeCtrl a b = mergeCtrl b a) ∧
    (forall a b c, mergeCtrl (mergeCtrl a b) c = mergeCtrl a (mergeCtrl b c)) ∧
    (forall a, mergeCtrl a a = a) ∧
    (forall a, mergeCtrl .paused a = .paused) ∧
    (forall a, mergeCtrl a .paused = .paused) := by
  constructor
  · intro a b
    cases a <;> cases b <;> rfl
  constructor
  · intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  constructor
  · intro a
    cases a <;> rfl
  constructor
  · intro a
    cases a <;> rfl
  · intro a
    cases a <;> rfl

theorem ctrlFold_permutation {xs ys : List Ctrl} (hp : ListPerm xs ys) :
    ctrlFold xs = ctrlFold ys := by
  induction hp with
  | nil => rfl
  | cons x hp ih => exact congrArg (mergeCtrl x) ih
  | swap x y xs =>
      cases x <;> cases y <;> cases (ctrlFold xs) <;> rfl
  | trans hxy hyz ihx ihy => exact Eq.trans ihx ihy

theorem resumeAt_correctness :
    (forall p i, resumeAt p i = .running ↔ p < i) ∧
    (forall p i, i <= p -> resumeAt p i = .paused) := by
  constructor
  · intro p i
    unfold resumeAt
    by_cases h : p < i
    · rw [ite_eq_left h]
      constructor
      · intro hr
        exact h
      · intro hp
        rfl
    · rw [ite_eq_right h]
      constructor
      · intro hr
        cases hr
      · intro hp
        exact False.elim (h hp)
  · intro p i hi
    unfold resumeAt
    have hnot : Not (p < i) := Nat.not_lt_of_ge hi
    rw [ite_eq_right hnot]

structure RepoLog where
  headHash : Nat
  epoch : Nat
  ctrl : Ctrl

def advance (l : RepoLog) (_p : Patch) : RepoLog :=
  { headHash := l.headHash + 1, epoch := l.epoch, ctrl := l.ctrl }

def casCommit (l : RepoLog) (h e : Nat) (p : Patch) : Option RepoLog :=
  if l.ctrl = .running ∧ h = l.headHash ∧ e = l.epoch then some (advance l p) else none

def commitOr (l : RepoLog) (h e : Nat) (p : Patch) : RepoLog :=
  (casCommit l h e p).getD l

def foldPatches (s : RepoState) (ps : List Patch) : RepoState :=
  match ps with
  | [] => s
  | p :: rest => foldPatches (applyPatch s p) rest

inductive AcceptedTrace : RepoLog -> RepoState -> List Patch -> RepoLog -> RepoState -> Prop where
  | nil (l : RepoLog) (s : RepoState) : AcceptedTrace l s [] l s
  | step {l lmid lfinal : RepoLog} {s sfinal : RepoState} {p : Patch} {ps : List Patch} :
      casCommit l l.headHash l.epoch p = some lmid ->
      AcceptedTrace lmid (applyPatch s p) ps lfinal sfinal ->
      AcceptedTrace l s (p :: ps) lfinal sfinal


theorem casCommit_succeeds_iff (l out : RepoLog) (h e : Nat) (p : Patch) :
    casCommit l h e p = some out ↔
      l.ctrl = .running ∧ h = l.headHash ∧ e = l.epoch ∧ out = advance l p := by
  constructor
  · intro hcas
    unfold casCommit at hcas
    by_cases hc : l.ctrl = .running ∧ h = l.headHash ∧ e = l.epoch
    · rw [ite_eq_left hc] at hcas
      have hout : advance l p = out := Option.some.inj hcas
      exact ⟨hc.1, hc.2.1, hc.2.2, Eq.symm hout⟩
    · rw [ite_eq_right hc] at hcas
      cases hcas
  · intro hgood
    unfold casCommit
    rw [ite_eq_left ⟨hgood.1, hgood.2.1, hgood.2.2.1⟩]
    rw [hgood.2.2.2]

theorem advance_epoch_ctrl_head (l : RepoLog) (p : Patch) :
    (advance l p).epoch = l.epoch ∧
    (advance l p).ctrl = l.ctrl ∧
    (advance l p).headHash = l.headHash + 1 :=
  ⟨rfl, rfl, rfl⟩

theorem casCommit_current_success (l : RepoLog) (p : Patch) (hctrl : l.ctrl = .running) :
    casCommit l l.headHash l.epoch p = some (advance l p) := by
  unfold casCommit
  rw [ite_eq_left ⟨hctrl, rfl, rfl⟩]

theorem casCommit_rejection_correctness :
    (forall l h e p, h ≠ l.headHash -> casCommit l h e p = none) ∧
    (forall l h e p, e ≠ l.epoch -> casCommit l h e p = none) ∧
    (forall l h e p, l.ctrl = .paused -> casCommit l h e p = none) ∧
    (forall l h e p, h ≠ l.headHash -> commitOr l h e p = l) := by
  constructor
  · intro l h e p hh
    unfold casCommit
    have hc : Not (l.ctrl = .running ∧ h = l.headHash ∧ e = l.epoch) := by
      intro hgood
      exact hh hgood.2.1
    rw [ite_eq_right hc]
  constructor
  · intro l h e p he
    unfold casCommit
    have hc : Not (l.ctrl = .running ∧ h = l.headHash ∧ e = l.epoch) := by
      intro hgood
      exact he hgood.2.2
    rw [ite_eq_right hc]
  constructor
  · intro l h e p hp
    unfold casCommit
    have hc : Not (l.ctrl = .running ∧ h = l.headHash ∧ e = l.epoch) := by
      intro hgood
      rw [hp] at hgood
      cases hgood.1
    rw [ite_eq_right hc]
  · intro l h e p hh
    unfold commitOr
    have hnone : casCommit l h e p = none := by
      unfold casCommit
      have hc : Not (l.ctrl = .running ∧ h = l.headHash ∧ e = l.epoch) := by
        intro hgood
        exact hh hgood.2.1
      rw [ite_eq_right hc]
    rw [hnone]
    rfl


theorem concurrent_stale_head_rejected_no_lost_update (l0 l1 : RepoLog) (p1 p2 : Patch)
    (hr : l0.ctrl = .running) (hc : casCommit l0 l0.headHash l0.epoch p1 = some l1) :
    l1.headHash = l0.headHash + 1 ∧ casCommit l1 l0.headHash l0.epoch p2 = none ∧
      commitOr l1 l0.headHash l0.epoch p2 = l1 := by
  have hout := Option.some.inj ((casCommit_current_success l0 p1 hr).symm.trans hc)
  have hh : l1.headHash = l0.headHash + 1 := congrArg RepoLog.headHash hout.symm
  have stale : l0.headHash ≠ l1.headHash := by
    rw [hh]
    exact Nat.ne_of_lt (Nat.lt_succ_self _)
  exact ⟨hh, casCommit_rejection_correctness.1 _ _ _ _ stale,
    casCommit_rejection_correctness.2.2.2 _ _ _ _ stale⟩

theorem zombie_epoch_lt_rejected (l : RepoLog) (h e : Nat) (p : Patch) (he : e < l.epoch) :
    casCommit l h e p = none := casCommit_rejection_correctness.2.1 _ _ _ _ (Nat.ne_of_lt he)
theorem acceptedTrace_fold_stateeq {l lf : RepoLog} {s sf : RepoState} {ps : List Patch}
    (ht : AcceptedTrace l s ps lf sf) : StateEq sf (foldPatches s ps) := by
  induction ht with
  | nil l s => exact stateEq_refl s
  | step hcas ht ih => exact ih

theorem rebased_two_step_chain (a b : Owns) (hdis : Disjoint a b)
    (l : RepoLog) (pa pb : Patch) (ha : WritesWithin a pa) (hb : WritesWithin b pb)
    (hctrl : l.ctrl = .running) (s : RepoState) :
    casCommit l l.headHash l.epoch pa = some (advance l pa) ∧
    casCommit (advance l pa) (advance l pa).headHash (advance l pa).epoch pb = some (advance (advance l pa) pb) ∧
    (advance (advance l pa) pb).headHash = l.headHash + 2 ∧
    (advance (advance l pa) pb).epoch = l.epoch ∧
    (advance (advance l pa) pb).ctrl = l.ctrl ∧
    StateEq (applyPatch (applyPatch s pa) pb) (applyPatch (applyPatch s pb) pa) := by
  constructor
  · exact casCommit_current_success l pa hctrl
  constructor
  · exact casCommit_current_success (advance l pa) pb hctrl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  · exact disjoint_patch_commutation a b hdis s pa pb ha hb


theorem retry_budget_saturation (B : Nat) : B + 8 * B = 9 * B :=
  (Nat.add_comm B (8 * B)).trans (Nat.succ_mul 8 B).symm

theorem retry_budget_ceiling (B init esc : Nat) (h1 : init <= B) (h2 : esc <= 8 * B) : init + esc <= 9 * B := by
  rw [← retry_budget_saturation B]
  exact Nat.add_le_add h1 h2

theorem retry_budget_overflow (B : Nat) : 9 * B < B + 8 * B + 1 := by
  rw [retry_budget_saturation B]
  exact Nat.lt_succ_self _

theorem mul_assoc_nat (x y z : Nat) : x * y * z = x * (y * z) := by
  induction z with
  | zero => rfl
  | succ z ih => exact (congrArg (fun n => n + x*y) ih).trans (Nat.mul_add x (y*z) y).symm

theorem mul_left_comm_nat (x y z : Nat) : x * (y * z) = y * (x * z) := by
  rw [← mul_assoc_nat, Nat.mul_comm x y, mul_assoc_nat]

theorem linear_scaling_8x_le_9x (c n : Nat) : c * (8 * n) = 8 * (c * n) ∧ c * (8 * n) <= 9 * (c * n) := by
  have h := mul_left_comm_nat c 8 n
  exact ⟨h, h ▸ Nat.mul_le_mul_right (c*n) (show 8 <= 9 by decide)⟩

theorem quadratic_scaling_64x_gt_9x (c n : Nat) (hc : 0 < c) (hn : 0 < n) :
    c * (8 * n) * (8 * n) = 64 * (c * n * n) ∧ 9 * (c * n * n) < c * (8 * n) * (8 * n) := by
  have h : c * (8 * n) * (8 * n) = 64 * (c*n*n) := by
    rw [mul_left_comm_nat c 8 n, mul_assoc_nat 8 (c*n) (8*n), mul_left_comm_nat (c*n) 8 n,
      ← mul_assoc_nat 8 8 ((c*n)*n)]
  rw [h]
  exact ⟨rfl, Nat.mul_lt_mul_of_pos_right (show 9 < 64 by decide) (Nat.mul_pos (Nat.mul_pos hc hn) hn)⟩

def workNLogN (a b k : Nat) : Nat := a * (2 ^ k) + b * (2 ^ k) * k

theorem nlogn_scaling_8x_le_9x_iff (a b k : Nat) :
    workNLogN a b (k + 3) <= 9 * workNLogN a b k ↔ 24 * b <= a + b * k := by
  let m := a + b*k
  have fact (j : Nat) : workNLogN a b j = 2^j * (a+b*j) := by
    unfold workNLogN
    rw [Nat.mul_add, ← mul_assoc_nat (2^j) b j, Nat.mul_comm (2^j) a, Nat.mul_comm (2^j) b]
  have pow8 : 2^(k+3) = 2^k * 8 := by
    change ((2^k * 2) * 2) * 2 = _
    rw [mul_assoc_nat (2^k * 2) 2 2, mul_assoc_nat (2^k) 2 (2*2)]
  have grow : 8 * (a+b*(k+3)) = 8*m+24*b := by
    rw [Nat.mul_add b k 3, ← Nat.add_assoc, Nat.mul_add 8, Nat.mul_comm b 3, ← mul_assoc_nat 8 3 b]
  have lhs : workNLogN a b (k+3) = 2^k * (8*m+24*b) := by
    rw [fact, pow8, mul_assoc_nat, grow]
  have rhs : 9 * workNLogN a b k = 2^k * (8*m+m) := by
    rw [fact, mul_left_comm_nat 9, Nat.succ_mul 8 m]
  rw [lhs, rhs]
  constructor
  · intro h
    have hc := Nat.le_of_mul_le_mul_left h (Nat.pow_pos (show 0 < 2 by decide))
    exact Nat.le_of_not_gt (fun hgt => Nat.not_le_of_gt (Nat.add_lt_add_left hgt (8*m)) hc)
  · intro h
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left h (8*m))
end W9
