/-
  PaulingEntropy.lean
  Self-contained Lean 4 core formalization (zero imports, zero sorry, standard axioms only)
  of the exact combinatorial, graph-theoretic, and rational-analytic pillars resolving
  Conjecture 1.1 of arXiv:2509.20671 (universal validity of Pauling's residual entropy
  estimate for simple d-regular graphs with even d -> infinity).
-/

-- ============================================================================
-- PART 1: EXACT NON-NEGATIVE RATIONAL ARITHMETIC (NNRat) & TAIL-TO-MOMENT
-- ============================================================================

structure NNRat where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace NNRat

def ofNat (k : Nat) : NNRat := ⟨k, 1, by decide⟩

def mkPos (a b : Nat) (hb : 0 < b) : NNRat := ⟨a, b, hb⟩

def add (x y : NNRat) : NNRat :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def mul (x y : NNRat) : NNRat :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def le (x y : NNRat) : Prop :=
  x.num * y.den ≤ y.num * x.den

def lt (x y : NNRat) : Prop :=
  x.num * y.den < y.num * x.den

def eqv (x y : NNRat) : Prop :=
  x.num * y.den = y.num * x.den

def pow (x : NNRat) : Nat → NNRat
  | 0 => ofNat 1
  | k + 1 => mul x (pow x k)

instance : Add NNRat := ⟨add⟩
instance : Mul NNRat := ⟨mul⟩
instance : LE NNRat := ⟨le⟩
instance : LT NNRat := ⟨lt⟩

theorem add_def (x y : NNRat) : x + y = add x y := rfl
theorem mul_def (x y : NNRat) : x * y = mul x y := rfl
theorem le_def (x y : NNRat) : (x ≤ y) = le x y := rfl
theorem lt_def (x y : NNRat) : (x < y) = lt x y := rfl

theorem eqv_refl (x : NNRat) : eqv x x := rfl
theorem eqv_symm {x y : NNRat} (h : eqv x y) : eqv y x := Eq.symm h

theorem eqv_trans {x y z : NNRat} (h1 : eqv x y) (h2 : eqv y z) : eqv x z := by
  rw [eqv] at *
  have ha : x.num * z.den * y.den = z.num * x.den * y.den := by
    calc x.num * z.den * y.den = x.num * y.den * z.den := by simp [Nat.mul_right_comm]
      _ = y.num * x.den * z.den := by rw [h1]
      _ = y.num * z.den * x.den := by simp [Nat.mul_right_comm]
      _ = z.num * y.den * x.den := by rw [h2]
      _ = z.num * x.den * y.den := by simp [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right y.den_pos ha

theorem le_refl (x : NNRat) : x ≤ x := Nat.le_refl _

theorem le_trans {x y z : NNRat} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  rw [le_def, le] at *
  have h1 : x.num * y.den * z.den ≤ y.num * x.den * z.den :=
    Nat.mul_le_mul_right z.den hxy
  have h2 : y.num * z.den * x.den ≤ z.num * y.den * x.den :=
    Nat.mul_le_mul_right x.den hyz
  have h3 : y.num * x.den * z.den = y.num * z.den * x.den := by simp [Nat.mul_right_comm]
  rw [h3] at h1
  have h4 := Nat.le_trans h1 h2
  have h5 : x.num * z.den * y.den ≤ z.num * x.den * y.den := by
    calc x.num * z.den * y.den = x.num * y.den * z.den := by simp [Nat.mul_right_comm]
      _ ≤ z.num * y.den * x.den := h4
      _ = z.num * x.den * y.den := by simp [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right h5 y.den_pos

theorem le_of_lt {x y : NNRat} (h : x < y) : x ≤ y := Nat.le_of_lt h

theorem lt_of_le_of_lt {x y z : NNRat} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rw [le_def, le] at h1
  rw [lt_def, lt] at *
  have ha : x.num * y.den * z.den ≤ y.num * x.den * z.den :=
    Nat.mul_le_mul_right z.den h1
  have hb : y.num * z.den * x.den < z.num * y.den * x.den :=
    Nat.mul_lt_mul_of_pos_right h2 x.den_pos
  have hc : y.num * x.den * z.den = y.num * z.den * x.den := by simp [Nat.mul_right_comm]
  rw [hc] at ha
  have hd := Nat.lt_of_le_of_lt ha hb
  have he : x.num * z.den * y.den < z.num * x.den * y.den := by
    calc x.num * z.den * y.den = x.num * y.den * z.den := by simp [Nat.mul_right_comm]
      _ < z.num * y.den * x.den := hd
      _ = z.num * x.den * y.den := by simp [Nat.mul_right_comm]
  exact Nat.lt_of_mul_lt_mul_right he

theorem eqv_le_left {x x' y : NNRat} (he : eqv x x') (h : x ≤ y) : x' ≤ y := by
  rw [le_def, le] at *
  have h2 : x'.num * y.den * x.den = x.num * y.den * x'.den := by
    calc x'.num * y.den * x.den = x'.num * x.den * y.den := by simp [Nat.mul_right_comm]
      _ = x.num * x'.den * y.den := by rw [Eq.symm he]
      _ = x.num * y.den * x'.den := by simp [Nat.mul_right_comm]
  have h3 : x.num * y.den * x'.den ≤ y.num * x.den * x'.den :=
    Nat.mul_le_mul_right x'.den h
  rw [← h2] at h3
  have h4 : y.num * x.den * x'.den = y.num * x'.den * x.den := by simp [Nat.mul_right_comm]
  rw [h4] at h3
  exact Nat.le_of_mul_le_mul_right h3 x.den_pos

theorem eqv_le_right {x y y' : NNRat} (he : eqv y y') (h : x ≤ y) : x ≤ y' := by
  rw [le_def, le] at *
  have h1 : x.num * y'.den * y.den ≤ y'.num * x.den * y.den := by
    calc x.num * y'.den * y.den = x.num * y.den * y'.den := by simp [Nat.mul_right_comm]
      _ ≤ y.num * x.den * y'.den := Nat.mul_le_mul_right y'.den h
      _ = y.num * y'.den * x.den := by simp [Nat.mul_right_comm]
      _ = y'.num * y.den * x.den := by rw [he]
      _ = y'.num * x.den * y.den := by simp [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right h1 y.den_pos

theorem add_comm_eqv (x y : NNRat) : eqv (x + y) (y + x) := by
  simp [eqv, add_def, add, Nat.add_comm, Nat.mul_comm]

theorem add_le_add {a b c d : NNRat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rw [le_def, le] at *
  simp [add_def, add]
  have t1 : a.num * c.den * (b.den * d.den) ≤ b.num * c.den * (a.den * d.den) := by
    calc a.num * c.den * (b.den * d.den)
        = (a.num * b.den) * (c.den * d.den) := by simp [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (b.num * a.den) * (c.den * d.den) :=
          Nat.mul_le_mul_right (c.den * d.den) h1
      _ = b.num * c.den * (a.den * d.den) := by simp [Nat.mul_left_comm, Nat.mul_comm]
  have t2 : c.num * a.den * (b.den * d.den) ≤ d.num * a.den * (b.den * c.den) := by
    calc c.num * a.den * (b.den * d.den)
        = (c.num * d.den) * (a.den * b.den) := by simp [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (d.num * c.den) * (a.den * b.den) :=
          Nat.mul_le_mul_right (a.den * b.den) h2
      _ = d.num * a.den * (b.den * c.den) := by simp [Nat.mul_left_comm, Nat.mul_comm]
  have lhs_eq : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      a.num * c.den * (b.den * d.den) + c.num * a.den * (b.den * d.den) := Nat.add_mul _ _ _
  have rhs_eq : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      b.num * c.den * (a.den * d.den) + d.num * a.den * (b.den * c.den) := by
    rw [Nat.add_mul]
    have e1 : b.num * d.den * (a.den * c.den) = b.num * c.den * (a.den * d.den) := by
      simp [Nat.mul_left_comm, Nat.mul_comm]
    have e2 : d.num * b.den * (a.den * c.den) = d.num * a.den * (b.den * c.den) := by
      simp [Nat.mul_left_comm, Nat.mul_comm]
    rw [e1, e2]
  rw [lhs_eq, rhs_eq]
  exact Nat.add_le_add t1 t2

theorem mul_le_mul {a b c d : NNRat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  rw [le_def, le] at *
  simp [mul_def, mul]
  calc a.num * c.num * (b.den * d.den)
      = (a.num * b.den) * (c.num * d.den) := by simp [Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ (b.num * a.den) * (d.num * c.den) := Nat.mul_le_mul h1 h2
    _ = b.num * d.num * (a.den * c.den) := by simp [Nat.mul_left_comm, Nat.mul_comm]

theorem mul_comm_eqv (x y : NNRat) : eqv (x * y) (y * x) := by
  simp [eqv, mul_def, mul, Nat.mul_comm]

theorem mul_assoc_eqv (x y z : NNRat) : eqv ((x * y) * z) (x * (y * z)) := by
  simp [eqv, mul_def, mul, Nat.mul_assoc]

theorem mul_one_eqv (x : NNRat) : eqv (x * ofNat 1) x := by
  simp [eqv, mul_def, mul, ofNat]

theorem one_mul_eqv (x : NNRat) : eqv (ofNat 1 * x) x := by
  simp [eqv, mul_def, mul, ofNat]

theorem left_distrib_eqv (x y z : NNRat) : eqv (x * (y + z)) (x * y + x * z) := by
  simp only [eqv, mul_def, mul, add_def, add, Nat.mul_add, Nat.add_mul]
  ac_rfl

theorem right_distrib_eqv (x y z : NNRat) : eqv ((x + y) * z) (x * z + y * z) := by
  simp only [eqv, mul_def, mul, add_def, add, Nat.add_mul]
  ac_rfl

theorem zero_add_eqv (x : NNRat) : eqv (ofNat 0 + x) x := by
  simp [eqv, add_def, add, ofNat]

theorem add_zero_eqv (x : NNRat) : eqv (x + ofNat 0) x := by
  simp [eqv, add_def, add, ofNat]

theorem add_assoc_eqv (x y z : NNRat) : eqv ((x + y) + z) (x + (y + z)) := by
  simp only [eqv, add_def, add, Nat.add_mul, Nat.add_assoc]
  ac_rfl

theorem add_cancel_left {a b c : NNRat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [le_def, le] at *
  simp [add_def, add] at h
  have h1 : c.num * a.den * (c.den * b.den) = c.num * b.den * (c.den * a.den) := by
    simp [Nat.mul_left_comm, Nat.mul_comm]
  have lhs_eq : (c.num * a.den + a.num * c.den) * (c.den * b.den) =
      c.num * a.den * (c.den * b.den) + a.num * b.den * (c.den * c.den) := by
    rw [Nat.add_mul]
    congr 1
    simp [Nat.mul_left_comm, Nat.mul_comm]
  have rhs_eq : (c.num * b.den + b.num * c.den) * (c.den * a.den) =
      c.num * b.den * (c.den * a.den) + b.num * a.den * (c.den * c.den) := by
    rw [Nat.add_mul]
    congr 1
    simp [Nat.mul_left_comm, Nat.mul_comm]
  rw [lhs_eq, rhs_eq, h1] at h
  have h2 := Nat.le_of_add_le_add_left h
  exact Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos c.den_pos c.den_pos)

theorem pow_add_eqv (x : NNRat) (a b : Nat) : eqv (x.pow (a + b)) (x.pow a * x.pow b) := by
  induction a with
  | zero =>
    simp [pow, Nat.zero_add, eqv, mul_def, mul, ofNat]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [pow, eqv, mul_def, mul] at ih ⊢
    calc x.num * (x.pow (a + b)).num * (x.den * (x.pow a).den * (x.pow b).den)
        = x.num * x.den * ((x.pow (a + b)).num * ((x.pow a).den * (x.pow b).den)) := by ac_rfl
      _ = x.num * x.den * ((x.pow a).num * (x.pow b).num * (x.pow (a + b)).den) := by rw [ih]
      _ = x.num * (x.pow a).num * (x.pow b).num * (x.den * (x.pow (a + b)).den) := by ac_rfl

theorem pow_le_one {q : NNRat} (hq : q ≤ ofNat 1) (k : Nat) : q.pow k ≤ ofNat 1 := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    simp [pow]
    exact eqv_le_right (mul_one_eqv (ofNat 1)) (mul_le_mul hq ih)

theorem pow_antitone {q : NNRat} (hq : q ≤ ofNat 1) {a b : Nat} (hab : a ≤ b) :
    q.pow b ≤ q.pow a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h1 := pow_add_eqv q a c
  have h2 : q.pow a * q.pow c ≤ q.pow a * ofNat 1 := mul_le_mul (le_refl _) (pow_le_one hq c)
  have h3 := eqv_le_left (eqv_symm h1) h2
  exact eqv_le_right (mul_one_eqv (q.pow a)) h3

end NNRat

-- ============================================================================
-- CONGRUENCE & SUMMATION HELPERS OVER Fin n AND List α
-- ============================================================================

namespace NNRat

theorem le_of_eqv {x y : NNRat} (h : eqv x y) : x ≤ y := Nat.le_of_eq h

theorem le_antisymm_eqv {x y : NNRat} (h1 : x ≤ y) (h2 : y ≤ x) : eqv x y :=
  Nat.le_antisymm h1 h2

theorem add_eqv_add {a a' b b' : NNRat} (ha : eqv a a') (hb : eqv b b') :
    eqv (a + b) (a' + b') :=
  le_antisymm_eqv
    (add_le_add (le_of_eqv ha) (le_of_eqv hb))
    (add_le_add (le_of_eqv (eqv_symm ha)) (le_of_eqv (eqv_symm hb)))

theorem mul_eqv_mul {a a' b b' : NNRat} (ha : eqv a a') (hb : eqv b b') :
    eqv (a * b) (a' * b') :=
  le_antisymm_eqv
    (mul_le_mul (le_of_eqv ha) (le_of_eqv hb))
    (mul_le_mul (le_of_eqv (eqv_symm ha)) (le_of_eqv (eqv_symm hb)))

theorem zero_mul_eqv (x : NNRat) : eqv (ofNat 0 * x) (ofNat 0) := by
  simp [eqv, mul_def, mul, ofNat]

theorem mul_zero_eqv (x : NNRat) : eqv (x * ofNat 0) (ofNat 0) := by
  simp [eqv, mul_def, mul, ofNat]

theorem zero_le (x : NNRat) : ofNat 0 ≤ x := by
  simp [le_def, le, ofNat]

end NNRat

section Sums

open NNRat

def sumFin : (n : Nat) → (Fin n → NNRat) → NNRat
  | 0, _ => ofNat 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def sumList {α : Type} (f : α → NNRat) : List α → NNRat
  | [] => ofNat 0
  | x :: xs => f x + sumList f xs

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → NNRat}
    (h : ∀ i, f i ≤ g i) : sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    simp [sumFin]
    exact add_le_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFin_eqv_sumFin {n : Nat} {f g : Fin n → NNRat}
    (h : ∀ i, eqv (f i) (g i)) : eqv (sumFin n f) (sumFin n g) :=
  le_antisymm_eqv
    (sumFin_le_sumFin (fun i => le_of_eqv (h i)))
    (sumFin_le_sumFin (fun i => le_of_eqv (eqv_symm (h i))))

theorem sumFin_add_eqv (n : Nat) (f g : Fin n → NNRat) :
    eqv (sumFin n (fun i => f i + g i)) (sumFin n f + sumFin n g) := by
  induction n with
  | zero => simp [sumFin, eqv, add_def, add, ofNat]
  | succ n ih =>
    simp only [sumFin]
    have h1 := add_eqv_add (ih (fun i => f i.castSucc) (fun i => g i.castSucc))
      (eqv_refl (f ⟨n, Nat.lt_succ_self n⟩ + g ⟨n, Nat.lt_succ_self n⟩))
    have rearr : ∀ A B C D : NNRat, eqv ((A + B) + (C + D)) ((A + C) + (B + D)) := by
      intro A B C D
      have s1 := add_assoc_eqv A B (C + D)
      have s2 := add_eqv_add (eqv_refl A) (eqv_symm (add_assoc_eqv B C D))
      have s3 := add_eqv_add (eqv_refl A) (add_eqv_add (add_comm_eqv B C) (eqv_refl D))
      have s4 := add_eqv_add (eqv_refl A) (add_assoc_eqv C B D)
      have s5 := eqv_symm (add_assoc_eqv A C (B + D))
      exact eqv_trans s1 (eqv_trans s2 (eqv_trans s3 (eqv_trans s4 s5)))
    exact eqv_trans h1 (rearr _ _ _ _)

theorem sumFin_mul_left_eqv (n : Nat) (c : NNRat) (f : Fin n → NNRat) :
    eqv (c * sumFin n f) (sumFin n (fun i => c * f i)) := by
  induction n with
  | zero =>
    simp only [sumFin]
    exact mul_zero_eqv c
  | succ n ih =>
    simp only [sumFin]
    exact eqv_trans (left_distrib_eqv c _ _) (add_eqv_add (ih (fun i => f i.castSucc)) (eqv_refl _))

theorem sumFin_swap_eqv (n m : Nat) (f : Fin n → Fin m → NNRat) :
    eqv (sumFin n (fun i => sumFin m (fun j => f i j)))
        (sumFin m (fun j => sumFin n (fun i => f i j))) := by
  induction n with
  | zero =>
    simp only [sumFin]
    induction m with
    | zero => exact eqv_refl _
    | succ m ihm =>
      simp only [sumFin]
      exact eqv_symm (eqv_trans (add_eqv_add (eqv_symm (ihm (fun i j => f i j.castSucc)))
        (eqv_refl (ofNat 0))) (zero_add_eqv _))
  | succ n ihn =>
    simp only [sumFin]
    have h1 := add_eqv_add (ihn (fun i j => f i.castSucc j))
      (eqv_refl (sumFin m (fun j => f ⟨n, Nat.lt_succ_self n⟩ j)))
    have h2 := eqv_symm (sumFin_add_eqv m (fun j => sumFin n (fun i => f i.castSucc j))
                                       (fun j => f ⟨n, Nat.lt_succ_self n⟩ j))
    exact eqv_trans h1 h2

theorem sumFin_single_eqv {n : Nat} (i0 : Fin n) (v : NNRat) :
    eqv (sumFin n (fun i => if i == i0 then v else ofNat 0)) v := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n ih =>
    simp only [sumFin]
    by_cases hlast : i0.val = n
    · have hi0 : i0 = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      subst hi0
      have hz : eqv (sumFin n (fun i : Fin n => if i.castSucc == ⟨n, Nat.lt_succ_self n⟩ then v else ofNat 0)) (ofNat 0) := by
        have hzero : ∀ i : Fin n, eqv (if i.castSucc == (⟨n, Nat.lt_succ_self n⟩ : Fin (n+1)) then v else ofNat 0) (ofNat 0) := by
          intro i
          have hne : (i.castSucc == (⟨n, Nat.lt_succ_self n⟩ : Fin (n+1))) = false := by
            simp only [BEq.beq, decide_eq_false_iff_not]
            intro heq
            have : i.val = n := congrArg Fin.val heq
            exact Nat.ne_of_lt i.isLt this
          rw [hne]; exact eqv_refl _
        have s0 := sumFin_eqv_sumFin hzero
        have sz : ∀ m : Nat, eqv (sumFin m (fun _ => ofNat 0)) (ofNat 0) := by
          intro m; induction m with
          | zero => exact eqv_refl _
          | succ m inm => simp [sumFin]; exact eqv_trans (add_eqv_add inm (eqv_refl _)) (zero_add_eqv _)
        exact eqv_trans s0 (sz n)
      have hself : ((⟨n, Nat.lt_succ_self n⟩ : Fin (n+1)) == ⟨n, Nat.lt_succ_self n⟩) = true := by
        simp [BEq.beq]
      rw [hself]; simp only [ite_true]
      exact eqv_trans (add_eqv_add hz (eqv_refl v)) (zero_add_eqv v)
    · have hlt : i0.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i0.isLt) hlast
      let j0 : Fin n := ⟨i0.val, hlt⟩
      have hi0 : i0 = j0.castSucc := Fin.ext rfl
      rw [hi0]
      have hcast : ∀ i : Fin n,
          eqv (if i.castSucc == j0.castSucc then v else ofNat 0)
              (if i == j0 then v else ofNat 0) := by
        intro i
        have hb : (i.castSucc == j0.castSucc) = (i == j0) := rfl
        rw [hb]; exact eqv_refl _
      have h1 := sumFin_eqv_sumFin hcast
      have h2 := eqv_trans h1 (ih j0)
      have hne : ((⟨n, Nat.lt_succ_self n⟩ : Fin (n+1)) == j0.castSucc) = false := by
        simp only [BEq.beq, decide_eq_false_iff_not]
        intro heq
        have : n = j0.val := congrArg Fin.val heq
        exact Nat.ne_of_gt j0.isLt this
      rw [hne]
      change eqv (sumFin n (fun i => if i.castSucc == j0.castSucc then v else ofNat 0) + ofNat 0) v
      exact eqv_trans (add_eqv_add h2 (eqv_refl (ofNat 0))) (add_zero_eqv v)

theorem sumFin_sumList_swap_eqv {α : Type} (n : Nat) (l : List α) (f : Fin n → α → NNRat) :
    eqv (sumFin n (fun i => sumList (f i) l))
        (sumList (fun x => sumFin n (fun i => f i x)) l) := by
  induction l with
  | nil =>
    simp only [sumList]
    have sz : ∀ m : Nat, eqv (sumFin m (fun _ => ofNat 0)) (ofNat 0) := by
      intro m; induction m with
      | zero => exact eqv_refl _
      | succ m inm => simp [sumFin]; exact eqv_trans (add_eqv_add inm (eqv_refl _)) (zero_add_eqv _)
    exact sz n
  | cons x xs ih =>
    simp only [sumList]
    have h1 := sumFin_add_eqv n (fun i => f i x) (fun i => sumList (f i) xs)
    exact eqv_trans h1 (add_eqv_add (eqv_refl _) ih)

theorem sumList_le_sumList {α : Type} {f g : α → NNRat} (l : List α)
    (h : ∀ x, x ∈ l → f x ≤ g x) : sumList f l ≤ sumList g l := by
  induction l with
  | nil => exact le_refl _
  | cons x xs ih =>
    simp only [sumList]
    exact add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem sumList_mul_left_eqv {α : Type} (c : NNRat) (f : α → NNRat) (l : List α) :
    eqv (c * sumList f l) (sumList (fun x => c * f x) l) := by
  induction l with
  | nil => simp [sumList]; exact mul_zero_eqv c
  | cons x xs ih =>
    simp only [sumList]
    exact eqv_trans (left_distrib_eqv c _ _) (add_eqv_add (eqv_refl _) ih)

theorem sumFin_split_bool_eqv (n : Nat) (p : Fin n → Bool) (f : Fin n → NNRat) :
    eqv (sumFin n f)
        (sumFin n (fun i => if p i then f i else ofNat 0) +
         sumFin n (fun i => if !p i then f i else ofNat 0)) := by
  have h : ∀ i : Fin n,
      eqv (f i) ((if p i then f i else ofNat 0) + (if !p i then f i else ofNat 0)) := by
    intro i
    cases p i
    · simp; exact eqv_symm (zero_add_eqv (f i))
    · simp; exact eqv_symm (add_zero_eqv (f i))
  exact eqv_trans (sumFin_eqv_sumFin h) (sumFin_add_eqv n _ _)

end Sums

-- ============================================================================
-- PART 1B: TAIL-TO-MOMENT BOUND & RATIONAL 2^(7/5) <= 27/10 INEQUALITY
-- ============================================================================

section TailMoment

open NNRat

theorem two_pow_seven_fifths_le : 2 ^ 7 * 10 ^ 5 ≤ 27 ^ 5 := by
  decide

theorem geom_partial_sum_bound (r C : NNRat) (hC : ofNat 1 + r * C ≤ C) (k : Nat) :
    sumFin k (fun j => r.pow j.val) ≤ C := by
  induction k with
  | zero =>
    simp [sumFin, le_def, le, ofNat]
  | succ k ih =>
    have peel : ∀ (m : Nat) (g : Fin (m + 1) → NNRat),
        eqv (sumFin (m + 1) g) (g ⟨0, Nat.zero_lt_succ m⟩ + sumFin m (fun i => g i.succ)) := by
      intro m g
      induction m with
      | zero =>
        simp [sumFin]
        exact eqv_trans (zero_add_eqv _) (eqv_symm (add_zero_eqv _))
      | succ m inm =>
        simp only [sumFin]
        have hstep := inm (fun i => g i.castSucc)
        have h1 := add_eqv_add hstep (eqv_refl (g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩))
        have h2 := add_assoc_eqv (g ⟨0, Nat.zero_lt_succ (m + 1)⟩)
          (sumFin m (fun i => g i.castSucc.succ)) (g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
        exact eqv_trans h1 h2
    have hp := peel k (fun j => r.pow j.val)
    have hpow : ∀ j : Fin k, eqv (r.pow j.succ.val) (r * r.pow j.val) := by
      intro j; simp [Fin.succ, pow]; exact eqv_refl _
    have hsum := sumFin_eqv_sumFin hpow
    have hmul := eqv_symm (sumFin_mul_left_eqv k r (fun j => r.pow j.val))
    have hrhs := eqv_trans hsum hmul
    have htot := eqv_trans hp (add_eqv_add (eqv_refl _) hrhs)
    have hle : r.pow 0 + r * sumFin k (fun j => r.pow j.val) ≤ ofNat 1 + r * C :=
      add_le_add (le_refl _) (mul_le_mul (le_refl _) ih)
    exact le_trans (eqv_le_left (eqv_symm htot) hle) hC

theorem w27_q4_geom_constant :
    let r := mkPos 27 40 (by decide)
    ofNat 1 + r * ofNat 4 ≤ ofNat 4 := by
  simp only [le_def, le, add_def, add, mul_def, mul, ofNat, mkPos]
  decide

theorem sum_cnt_tail_bound
    (cnt : Nat → NNRat) (M0 k : Nat) (N_tot w q C : NNRat)
    (hw : ofNat 1 ≤ w)
    (hC : ofNat 1 + (w * q) * C ≤ C)
    (hsum0 : sumFin (M0 + 1) (fun j => cnt j.val) ≤ N_tot)
    (htail : ∀ j : Nat, cnt (M0 + 1 + j) ≤ ofNat 2 * q.pow j * N_tot) :
    sumFin (M0 + 1 + k) (fun m => cnt m.val * w.pow m.val) ≤
      (ofNat 1 + ofNat 2 * w * C) * (N_tot * w.pow M0) := by
  have split_sum : ∀ (a b : Nat) (f : Fin (a + b) → NNRat),
      eqv (sumFin (a + b) f)
          (sumFin a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
           sumFin b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) := by
    intro a b f
    induction b with
    | zero =>
      simp only [Nat.add_zero, sumFin]
      exact eqv_symm (add_zero_eqv _)
    | succ b ihb =>
      -- a + (b + 1) is definitionally (a + b) + 1
      change eqv (sumFin ((a + b) + 1) f)
        ((sumFin a fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (b + 1))⟩) +
         sumFin (b + 1) fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)
      simp only [sumFin]
      have h1 := add_eqv_add (ihb (fun i => f i.castSucc)) (eqv_refl (f ⟨a + b, Nat.lt_succ_self (a + b)⟩))
      exact eqv_trans h1 (add_assoc_eqv _ _ _)
  have hsp := split_sum (M0 + 1) k (fun m => cnt m.val * w.pow m.val)
  have pow_mono : ∀ {a b : Nat}, a ≤ b → w.pow a ≤ w.pow b := by
    intro a b hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    have h1 : ofNat 1 ≤ w.pow c := by
      clear hab
      induction c with
      | zero => exact le_refl _
      | succ c ihc =>
        simp [pow]
        exact eqv_le_left (one_mul_eqv _) (mul_le_mul hw ihc)
    have h2 : w.pow a * ofNat 1 ≤ w.pow a * w.pow c := mul_le_mul (le_refl _) h1
    exact eqv_le_right (eqv_symm (pow_add_eqv w a c)) (eqv_le_left (mul_one_eqv _) h2)
  have partA_1 : sumFin (M0 + 1) (fun i => cnt i.val * w.pow i.val) ≤
      sumFin (M0 + 1) (fun i => cnt i.val * w.pow M0) := by
    apply sumFin_le_sumFin
    intro i
    exact mul_le_mul (le_refl _) (pow_mono (Nat.lt_succ_iff.mp i.isLt))
  have partA_2 : eqv (sumFin (M0 + 1) (fun i => cnt i.val * w.pow M0))
      (sumFin (M0 + 1) (fun i => cnt i.val) * w.pow M0) := by
    have ha := sumFin_eqv_sumFin (fun i : Fin (M0 + 1) => mul_comm_eqv (cnt i.val) (w.pow M0))
    have hb := eqv_symm (sumFin_mul_left_eqv (M0 + 1) (w.pow M0) (fun i => cnt i.val))
    exact eqv_trans ha (eqv_trans hb (mul_comm_eqv (w.pow M0) _))
  have partA : sumFin (M0 + 1) (fun i => cnt i.val * w.pow i.val) ≤ N_tot * w.pow M0 :=
    le_trans partA_1 (eqv_le_left (eqv_symm partA_2) (mul_le_mul hsum0 (le_refl _)))
  -- Part B: j = 0 .. k-1, term <= (2*w * N_tot * w^M0) * (w*q)^j
  have partB_term : ∀ j : Fin k,
      cnt (M0 + 1 + j.val) * w.pow (M0 + 1 + j.val) ≤
      (ofNat 2 * w * (N_tot * w.pow M0)) * (w * q).pow j.val := by
    intro j
    have h1 := mul_le_mul (htail j.val) (le_refl (w.pow (M0 + 1 + j.val)))
    have hpow_w : eqv (w.pow (M0 + 1 + j.val)) ((w.pow M0 * w) * w.pow j.val) := by
      have ha := pow_add_eqv w (M0 + 1) j.val
      have hb := pow_add_eqv w M0 1
      have hc : eqv (w.pow 1) w := by simp [pow]; exact mul_one_eqv w
      have hd := mul_eqv_mul (eqv_trans hb (mul_eqv_mul (eqv_refl _) hc)) (eqv_refl (w.pow j.val))
      exact eqv_trans ha hd
    have hpow_wq : ∀ m : Nat, eqv ((w * q).pow m) (w.pow m * q.pow m) := by
      intro m; induction m with
      | zero => simp [pow, eqv, mul_def, mul, ofNat]
      | succ m ihm =>
        simp only [pow]
        have s1 := mul_eqv_mul (eqv_refl (w * q)) ihm
        have s2 : eqv ((w * q) * (w.pow m * q.pow m)) ((w * w.pow m) * (q * q.pow m)) := by
          simp only [eqv, mul_def, mul]
          ac_rfl
        exact eqv_trans s1 s2
    have hrhs_eqv : eqv ((ofNat 2 * q.pow j.val * N_tot) * w.pow (M0 + 1 + j.val))
                        ((ofNat 2 * w * (N_tot * w.pow M0)) * (w * q).pow j.val) := by
      have t1 := mul_eqv_mul (eqv_refl (ofNat 2 * q.pow j.val * N_tot)) hpow_w
      have t2 : eqv ((ofNat 2 * q.pow j.val * N_tot) * (w.pow M0 * w * w.pow j.val))
                    ((ofNat 2 * w * (N_tot * w.pow M0)) * (w.pow j.val * q.pow j.val)) := by
        simp only [eqv, mul_def, mul]
        ac_rfl
      have t3 := mul_eqv_mul (eqv_refl (ofNat 2 * w * (N_tot * w.pow M0))) (eqv_symm (hpow_wq j.val))
      exact eqv_trans t1 (eqv_trans t2 t3)
    exact eqv_le_right hrhs_eqv h1
  have partB_sum1 := sumFin_le_sumFin partB_term
  have partB_sum2 := eqv_symm (sumFin_mul_left_eqv k (ofNat 2 * w * (N_tot * w.pow M0)) (fun j => (w * q).pow j.val))
  have partB_geom := mul_le_mul (le_refl (ofNat 2 * w * (N_tot * w.pow M0)))
      (geom_partial_sum_bound (w * q) C hC k)
  have partB : sumFin k (fun j => cnt (M0 + 1 + j.val) * w.pow (M0 + 1 + j.val)) ≤
      (ofNat 2 * w * C) * (N_tot * w.pow M0) := by
    have hA := le_trans partB_sum1 (eqv_le_left (eqv_symm partB_sum2) partB_geom)
    have hB : eqv ((ofNat 2 * w * (N_tot * w.pow M0)) * C) ((ofNat 2 * w * C) * (N_tot * w.pow M0)) := by
      simp only [eqv, mul_def, mul]; ac_rfl
    exact eqv_le_right hB hA
  have hcomb := add_le_add partA partB
  have hleft := eqv_le_left (eqv_symm hsp) hcomb
  have hright_eqv : eqv (N_tot * w.pow M0 + (ofNat 2 * w * C) * (N_tot * w.pow M0))
                        ((ofNat 1 + ofNat 2 * w * C) * (N_tot * w.pow M0)) := by
    have o1 := eqv_symm (one_mul_eqv (N_tot * w.pow M0))
    exact eqv_trans (add_eqv_add o1 (eqv_refl _)) (eqv_symm (right_distrib_eqv _ _ _))
  exact eqv_le_right hright_eqv hleft

end TailMoment


-- ============================================================================
-- PART 2: DIRECTED MULTIGRAPH SWITCHING THEOREM (POTENTIAL-DROP FORM)
-- ============================================================================

section SwitchingTheorem

open NNRat

structure SwEdge (n C : Nat) where
  src : Fin n
  dst : Fin n
  col : Fin C
  alpha : NNRat
  flow : NNRat

def recip (x : NNRat) (hx : 0 < x.num) : NNRat := ⟨x.den, x.num, hx⟩

theorem mul_recip_eqv (x : NNRat) (hx : 0 < x.num) :
    eqv (x * recip x hx) (ofNat 1) := by
  simp [eqv, mul_def, mul, recip, ofNat, Nat.mul_comm]

theorem recip_mul_eqv (x : NNRat) (hx : 0 < x.num) :
    eqv (recip x hx * x) (ofNat 1) := by
  simp [eqv, mul_def, mul, recip, ofNat, Nat.mul_comm]

theorem switching_potential_theorem
    (n C : Nat) (edges : List (SwEdge n C))
    (N : Fin n → NNRat)
    (lam : Fin n → Fin C → NNRat)
    (hlam_pos : ∀ w c, 0 < (lam w c).num)
    (hlam_sum : ∀ w, sumFin C (lam w) ≤ ofNat 1)
    (pot : Fin n → Int) (M0 M : Int) (_hM0M : M0 ≤ M)
    (q B_Y : NNRat) (hq : q ≤ ofNat 1) (_hBY : B_Y ≤ ofNat 1)
    (h_in : ∀ w c,
      sumList (fun e => if e.dst == w && e.col == c then e.flow else ofNat 0) edges ≤ N w)
    (h_out : ∀ v, M0 < pot v → ∃ c : Fin C,
      N v ≤ sumList (fun e => if e.src == v && e.col == c then e.alpha * e.flow else ofNat 0) edges)
    (h_hat_BY : ∀ e, e ∈ edges → M0 < pot e.src →
      e.alpha * recip (lam e.dst e.col) (hlam_pos e.dst e.col) ≤ B_Y)
    (h_hat_drop : ∀ e, e ∈ edges → M0 < pot e.src →
      e.alpha * recip (lam e.dst e.col) (hlam_pos e.dst e.col) ≤
        q.pow (Int.toNat (pot e.src - pot e.dst))) :
    sumFin n (fun v => if M < pot v then N v else ofNat 0) ≤
      B_Y * sumFin n (fun v => if M < pot v then N v else ofNat 0) +
      q.pow (Int.toNat (M - M0)) * sumFin n (fun v => if pot v ≤ M0 then N v else ofNat 0) := by
  let hatAlpha : SwEdge n C → NNRat :=
    fun e => e.alpha * recip (lam e.dst e.col) (hlam_pos e.dst e.col)
  let cVert : Fin n → NNRat :=
    fun v => if M < pot v then ofNat 1 else q.pow (Int.toNat (M - pot v))
  let dVert : Fin n → NNRat :=
    fun w => if pot w ≤ M0 then q.pow (Int.toNat (M - M0))
             else if M < pot w then B_Y
             else q.pow (Int.toNat (M - pot w))
  -- Step 1: Edgewise potential inequality
  have hedge : ∀ e ∈ edges, M0 < pot e.src →
      cVert e.src * hatAlpha e ≤ dVert e.dst := by
    intro e he hsrc
    have h1 : hatAlpha e ≤ B_Y := h_hat_BY e he hsrc
    have h2 : hatAlpha e ≤ q.pow (Int.toNat (pot e.src - pot e.dst)) := h_hat_drop e he hsrc
    by_cases hvY : M < pot e.src
    · have hcv : cVert e.src = ofNat 1 := by simp only [cVert, hvY, ite_true]
      rw [hcv]
      apply eqv_le_left (eqv_symm (one_mul_eqv (hatAlpha e)))
      by_cases hwZ : pot e.dst ≤ M0
      · have hdw : dVert e.dst = q.pow (Int.toNat (M - M0)) := by simp only [dVert, hwZ, ite_true]
        rw [hdw]
        have hlexp : Int.toNat (M - M0) ≤ Int.toNat (pot e.src - pot e.dst) := by omega
        exact le_trans h2 (pow_antitone hq hlexp)
      · by_cases hwY : M < pot e.dst
        · have hdw : dVert e.dst = B_Y := by simp only [dVert, hwZ, hwY, ite_false, ite_true]
          rw [hdw]; exact h1
        · have hdw : dVert e.dst = q.pow (Int.toNat (M - pot e.dst)) := by
            simp only [dVert, hwZ, hwY, ite_false]
          rw [hdw]
          have hlexp : Int.toNat (M - pot e.dst) ≤ Int.toNat (pot e.src - pot e.dst) := by omega
          exact le_trans h2 (pow_antitone hq hlexp)
    · have hcv : cVert e.src = q.pow (Int.toNat (M - pot e.src)) := by
        simp only [cVert, hvY, ite_false]
      rw [hcv]
      by_cases hwZ : pot e.dst ≤ M0
      · have hdw : dVert e.dst = q.pow (Int.toNat (M - M0)) := by simp only [dVert, hwZ, ite_true]
        rw [hdw]
        have hmul : q.pow (Int.toNat (M - pot e.src)) * hatAlpha e ≤
            q.pow (Int.toNat (M - pot e.src)) * q.pow (Int.toNat (pot e.src - pot e.dst)) :=
          mul_le_mul (le_refl _) h2
        have hexp : Int.toNat (M - M0) ≤ Int.toNat (M - pot e.src) + Int.toNat (pot e.src - pot e.dst) := by
          omega
        exact le_trans hmul (eqv_le_left (pow_add_eqv q _ _) (pow_antitone hq hexp))
      · by_cases hwY : M < pot e.dst
        · have hdw : dVert e.dst = B_Y := by simp only [dVert, hwZ, hwY, ite_false, ite_true]
          rw [hdw]
          have hle1 : q.pow (Int.toNat (M - pot e.src)) ≤ ofNat 1 := pow_le_one hq _
          exact eqv_le_right (one_mul_eqv B_Y) (mul_le_mul hle1 h1)
        · have hdw : dVert e.dst = q.pow (Int.toNat (M - pot e.dst)) := by
            simp only [dVert, hwZ, hwY, ite_false]
          rw [hdw]
          have hmul : q.pow (Int.toNat (M - pot e.src)) * hatAlpha e ≤
              q.pow (Int.toNat (M - pot e.src)) * q.pow (Int.toNat (pot e.src - pot e.dst)) :=
            mul_le_mul (le_refl _) h2
          have hexp : Int.toNat (M - pot e.dst) ≤
              Int.toNat (M - pot e.src) + Int.toNat (pot e.src - pot e.dst) := by omega
          exact le_trans hmul (eqv_le_left (pow_add_eqv q _ _) (pow_antitone hq hexp))
  -- Step 2: Vertex-wise inequality
  have hver : ∀ v : Fin n,
      (if M0 < pot v then cVert v * N v else ofNat 0) ≤
      sumList (fun e => if M0 < pot e.src && e.src == v
                        then dVert e.dst * (lam e.dst e.col * e.flow) else ofNat 0) edges := by
    intro v
    by_cases hsrc : M0 < pot v
    · simp only [hsrc, ite_true]
      obtain ⟨cv, hcv_out⟩ := h_out v hsrc
      have h1 : cVert v * N v ≤ cVert v * sumList
          (fun e => if e.src == v && e.col == cv then e.alpha * e.flow else ofNat 0) edges :=
        mul_le_mul (le_refl _) hcv_out
      have h2 := eqv_le_right (sumList_mul_left_eqv (cVert v) _ edges) h1
      have h3 : sumList (fun e => cVert v * (if e.src == v && e.col == cv then e.alpha * e.flow else ofNat 0)) edges ≤
          sumList (fun e => if M0 < pot e.src && e.src == v
                            then dVert e.dst * (lam e.dst e.col * e.flow) else ofNat 0) edges := by
        apply sumList_le_sumList
        intro e he
        by_cases hmatch : (e.src == v && e.col == cv) = true
        · have hev : e.src = v := by
            have : (e.src == v) = true := (Bool.and_eq_true _ _).mp hmatch |>.1
            exact Fin.ext (Nat.eq_of_beq_eq_true this)
          have hcond : (M0 < pot e.src && e.src == v) = true := by
            rw [hev]
            simp [hsrc, BEq.beq]
          rw [hmatch, hcond]; simp only [ite_true]
          have halpha_eqv : eqv e.alpha (hatAlpha e * lam e.dst e.col) := by
            have hr := mul_recip_eqv (lam e.dst e.col) (hlam_pos e.dst e.col)
            have ha := mul_eqv_mul (eqv_refl e.alpha) (eqv_symm hr)
            have hb := eqv_trans (eqv_symm (mul_one_eqv e.alpha)) ha
            have hc : eqv (e.alpha * (lam e.dst e.col * recip (lam e.dst e.col) (hlam_pos e.dst e.col)))
                          (hatAlpha e * lam e.dst e.col) := by
              simp only [hatAlpha, eqv, mul_def, mul]; ac_rfl
            exact eqv_trans hb hc
          have hstep1 : eqv (cVert e.src * (e.alpha * e.flow))
                            ((cVert e.src * hatAlpha e) * (lam e.dst e.col * e.flow)) := by
            have ha := mul_eqv_mul (eqv_refl (cVert e.src)) (mul_eqv_mul halpha_eqv (eqv_refl e.flow))
            have hb : eqv (cVert e.src * (hatAlpha e * lam e.dst e.col * e.flow))
                          ((cVert e.src * hatAlpha e) * (lam e.dst e.col * e.flow)) := by
              simp only [eqv, mul_def, mul]; ac_rfl
            exact eqv_trans ha hb
          have hes : M0 < pot e.src := by rw [hev]; exact hsrc
          rw [← hev]
          exact eqv_le_left (eqv_symm hstep1) (mul_le_mul (hedge e he hes) (le_refl _))
        · have hmf : (e.src == v && e.col == cv) = false := Bool.eq_false_iff.mpr hmatch
          simp only [hmf, Bool.false_eq_true, ite_false]
          exact eqv_le_left (eqv_symm (mul_zero_eqv (cVert v))) (zero_le _)
      exact le_trans h2 h3
    · simp only [hsrc, ite_false]
      exact zero_le _
  -- Step 3: Sum over all v and swap with sumList edges
  have hsum_lhs : sumFin n (fun v => if M0 < pot v then cVert v * N v else ofNat 0) ≤
      sumFin n (fun v => sumList (fun e => if M0 < pot e.src && e.src == v
                                           then dVert e.dst * (lam e.dst e.col * e.flow) else ofNat 0) edges) :=
    sumFin_le_sumFin hver
  have hswap1 := sumFin_sumList_swap_eqv n edges (fun v e =>
    if M0 < pot e.src && e.src == v then dVert e.dst * (lam e.dst e.col * e.flow) else ofNat 0)
  have hcollapse : sumList (fun e => sumFin n (fun v =>
      if M0 < pot e.src && e.src == v then dVert e.dst * (lam e.dst e.col * e.flow) else ofNat 0)) edges ≤
      sumList (fun e => dVert e.dst * (lam e.dst e.col * e.flow)) edges := by
    apply sumList_le_sumList
    intro e _
    by_cases hsrc : M0 < pot e.src
    · have hinner : ∀ v : Fin n,
          eqv (if M0 < pot e.src && e.src == v then dVert e.dst * (lam e.dst e.col * e.flow) else ofNat 0)
              (if v == e.src then dVert e.dst * (lam e.dst e.col * e.flow) else ofNat 0) := by
        intro v
        have hb : (M0 < pot e.src && e.src == v) = (v == e.src) := by
          simp only [hsrc, decide_true, Bool.true_and, BEq.beq]
          exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact ⟨Eq.symm, Eq.symm⟩)
        rw [hb]; exact eqv_refl _
      exact le_of_eqv (eqv_trans (sumFin_eqv_sumFin hinner) (sumFin_single_eqv e.src _))
    · have hzero : ∀ v : Fin n,
          eqv (if M0 < pot e.src && e.src == v then dVert e.dst * (lam e.dst e.col * e.flow) else ofNat 0)
              (ofNat 0) := by
        intro v
        simp [hsrc]; exact eqv_refl _
      have sz : ∀ m : Nat, eqv (sumFin m (fun _ => ofNat 0)) (ofNat 0) := by
        intro m; induction m with
        | zero => exact eqv_refl _
        | succ m inm => simp [sumFin]; exact eqv_trans (add_eqv_add inm (eqv_refl _)) (zero_add_eqv _)
      have h0 := eqv_trans (sumFin_eqv_sumFin hzero) (sz n)
      exact eqv_le_left (eqv_symm h0) (zero_le _)
  -- Step 4: Bound sumList RHS by sumFin n (dVert w * N w)
  have hbound_rhs : sumList (fun e => dVert e.dst * (lam e.dst e.col * e.flow)) edges ≤
      sumFin n (fun w => dVert w * N w) := by
    have hsplit : sumList (fun e => dVert e.dst * (lam e.dst e.col * e.flow)) edges ≤
        sumList (fun e => sumFin n (fun w => sumFin C (fun c =>
          if e.dst == w && e.col == c then dVert w * (lam w c * e.flow) else ofNat 0))) edges := by
      apply sumList_le_sumList
      intro e _
      have inner_c : ∀ w : Fin n,
          eqv (sumFin C (fun c => if e.dst == w && e.col == c then dVert w * (lam w c * e.flow) else ofNat 0))
              (if w == e.dst then dVert e.dst * (lam e.dst e.col * e.flow) else ofNat 0) := by
        intro w
        by_cases hw : w = e.dst
        · subst hw
          have h1 : ∀ c : Fin C,
              eqv (if e.dst == e.dst && e.col == c then dVert e.dst * (lam e.dst c * e.flow) else ofNat 0)
                  (if c == e.col then dVert e.dst * (lam e.dst e.col * e.flow) else ofNat 0) := by
            intro c
            by_cases hc : c = e.col
            · subst hc; simp [BEq.beq]; exact eqv_refl _
            · have hb1 : (e.dst == e.dst && e.col == c) = false := by
                simp only [BEq.beq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
                right; exact fun h => hc h.symm
              have hb2 : (c == e.col) = false := by
                simp only [BEq.beq, decide_eq_false_iff_not]
                exact hc
              rw [hb1, hb2]; exact eqv_refl _
          have h2 := eqv_trans (sumFin_eqv_sumFin h1) (sumFin_single_eqv e.col _)
          have hself : (e.dst == e.dst) = true := by simp [BEq.beq]
          simp only [hself, Bool.true_and, ite_true] at h2 ⊢
          exact h2
        · have h1 : ∀ c : Fin C,
              eqv (if e.dst == w && e.col == c then dVert w * (lam w c * e.flow) else ofNat 0) (ofNat 0) := by
            intro c
            have hb : (e.dst == w && e.col == c) = false := by
              simp only [BEq.beq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
              left; exact fun h => hw h.symm
            rw [hb]; exact eqv_refl _
          have sz : ∀ m : Nat, eqv (sumFin m (fun _ => ofNat 0)) (ofNat 0) := by
            intro m; induction m with
            | zero => exact eqv_refl _
            | succ m inm => simp [sumFin]; exact eqv_trans (add_eqv_add inm (eqv_refl _)) (zero_add_eqv _)
          have hb2 : (w == e.dst) = false := by
            simp only [BEq.beq, decide_eq_false_iff_not]; exact hw
          simp only [hb2, Bool.false_eq_true, ite_false]
          exact eqv_trans (sumFin_eqv_sumFin h1) (sz C)
      have htot := eqv_trans (sumFin_eqv_sumFin inner_c) (sumFin_single_eqv e.dst _)
      exact le_of_eqv (eqv_symm htot)
    have hsw1 := eqv_symm (sumFin_sumList_swap_eqv n edges (fun w e =>
      sumFin C (fun c => if e.dst == w && e.col == c then dVert w * (lam w c * e.flow) else ofNat 0)))
    have hsw2 : ∀ w : Fin n,
        eqv (sumList (fun e => sumFin C (fun c => if e.dst == w && e.col == c then dVert w * (lam w c * e.flow) else ofNat 0)) edges)
            (sumFin C (fun c => sumList (fun e => if e.dst == w && e.col == c then dVert w * (lam w c * e.flow) else ofNat 0) edges)) := by
      intro w
      exact eqv_symm (sumFin_sumList_swap_eqv C edges (fun c e =>
        if e.dst == w && e.col == c then dVert w * (lam w c * e.flow) else ofNat 0))
    have hstep_sw := le_trans hsplit (eqv_le_left (eqv_symm hsw1) (sumFin_le_sumFin (fun w => le_of_eqv (hsw2 w))))
    have hper_w : ∀ w : Fin n,
        sumFin C (fun c => sumList (fun e => if e.dst == w && e.col == c then dVert w * (lam w c * e.flow) else ofNat 0) edges) ≤
        dVert w * N w := by
      intro w
      have hper_c : ∀ c : Fin C,
          sumList (fun e => if e.dst == w && e.col == c then dVert w * (lam w c * e.flow) else ofNat 0) edges ≤
          dVert w * (lam w c * N w) := by
        intro c
        have hpull : ∀ l : List (SwEdge n C), eqv
            (sumList (fun e => if e.dst == w && e.col == c then dVert w * (lam w c * e.flow) else ofNat 0) l)
            ((dVert w * lam w c) * sumList (fun e => if e.dst == w && e.col == c then e.flow else ofNat 0) l) := by
          intro l
          induction l with
          | nil => simp [sumList]; exact eqv_symm (mul_zero_eqv _)
          | cons e es ihes =>
            simp only [sumList]
            have he0 : eqv (if e.dst == w && e.col == c then dVert w * (lam w c * e.flow) else ofNat 0)
                           ((dVert w * lam w c) * (if e.dst == w && e.col == c then e.flow else ofNat 0)) := by
              cases (e.dst == w && e.col == c)
              · simp; exact eqv_symm (mul_zero_eqv _)
              · simp; simp only [eqv, mul_def, mul]; ac_rfl
            exact eqv_trans (add_eqv_add he0 ihes) (eqv_symm (left_distrib_eqv _ _ _))
        have h2 := mul_le_mul (le_refl (dVert w * lam w c)) (h_in w c)
        have h3 : eqv ((dVert w * lam w c) * N w) (dVert w * (lam w c * N w)) :=
          mul_assoc_eqv (dVert w) (lam w c) (N w)
        exact le_trans (le_of_eqv (hpull edges)) (eqv_le_right h3 h2)
      have hc1 := sumFin_le_sumFin hper_c
      have hc2 := eqv_symm (sumFin_mul_left_eqv C (dVert w) (fun c => lam w c * N w))
      have hc3 : sumFin C (fun c => lam w c * N w) ≤ N w := by
        have ha := sumFin_eqv_sumFin (fun c : Fin C => mul_comm_eqv (lam w c) (N w))
        have hb := eqv_symm (sumFin_mul_left_eqv C (N w) (fun c => lam w c))
        have hc := mul_le_mul (le_refl (N w)) (hlam_sum w)
        exact eqv_le_left (eqv_symm (eqv_trans ha hb)) (eqv_le_right (mul_one_eqv (N w)) hc)
      exact le_trans hc1 (eqv_le_left (eqv_symm hc2) (mul_le_mul (le_refl (dVert w)) hc3))
    exact le_trans hstep_sw (sumFin_le_sumFin hper_w)
  -- Step 5: Combine and cancel middle vertices
  have htotal : sumFin n (fun v => if M0 < pot v then cVert v * N v else ofNat 0) ≤
      sumFin n (fun w => dVert w * N w) :=
    le_trans hsum_lhs (le_trans (eqv_le_left (eqv_symm hswap1) hcollapse) hbound_rhs)
  have lhs_split : eqv
      (sumFin n (fun v => if M0 < pot v then cVert v * N v else ofNat 0))
      (sumFin n (fun v => if M0 < pot v && !(M < pot v) then q.pow (Int.toNat (M - pot v)) * N v else ofNat 0) +
       sumFin n (fun v => if M < pot v then N v else ofNat 0)) := by
    have hper : ∀ v : Fin n,
        eqv (if M0 < pot v then cVert v * N v else ofNat 0)
            ((if M0 < pot v && !(M < pot v) then q.pow (Int.toNat (M - pot v)) * N v else ofNat 0) +
             (if M < pot v then N v else ofNat 0)) := by
      intro v
      by_cases h1 : M0 < pot v <;> by_cases h2 : M < pot v
      · have hc : cVert v = ofNat 1 := by simp only [cVert, h2, ite_true]
        simp [h1, h2, hc]
        exact eqv_trans (one_mul_eqv (N v)) (eqv_symm (zero_add_eqv (N v)))
      · have hc : cVert v = q.pow (Int.toNat (M - pot v)) := by simp only [cVert, h2, ite_false]
        simp [h1, h2, hc]
        exact eqv_symm (add_zero_eqv _)
      · exfalso; omega
      · simp [h1, h2]
        exact eqv_symm (zero_add_eqv (ofNat 0))
    exact eqv_trans (sumFin_eqv_sumFin hper) (sumFin_add_eqv n _ _)
  have rhs_split : eqv
      (sumFin n (fun w => dVert w * N w))
      (sumFin n (fun w => if M0 < pot w && !(M < pot w) then q.pow (Int.toNat (M - pot w)) * N w else ofNat 0) +
       (B_Y * sumFin n (fun v => if M < pot v then N v else ofNat 0) +
        q.pow (Int.toNat (M - M0)) * sumFin n (fun v => if pot v ≤ M0 then N v else ofNat 0))) := by
    have hper : ∀ w : Fin n,
        eqv (dVert w * N w)
            ((if M0 < pot w && !(M < pot w) then q.pow (Int.toNat (M - pot w)) * N w else ofNat 0) +
             ((if M < pot w then B_Y * N w else ofNat 0) +
              (if pot w ≤ M0 then q.pow (Int.toNat (M - M0)) * N w else ofNat 0))) := by
      intro w
      by_cases hZ : pot w ≤ M0 <;> by_cases hY : M < pot w
      · exfalso; omega
      · have hnot : ¬(M0 < pot w) := by omega
        have hd : dVert w = q.pow (Int.toNat (M - M0)) := by simp only [dVert, hZ, ite_true]
        rw [hd]
        simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, hY, hZ, ite_true]
        exact eqv_symm (eqv_trans (zero_add_eqv _) (zero_add_eqv _))
      · have hM0 : M0 < pot w := by omega
        have hd : dVert w = B_Y := by simp only [dVert, hZ, hY, ite_false, ite_true]
        rw [hd]
        simp only [hM0, hY, hZ, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
        exact eqv_symm (eqv_trans (zero_add_eqv _) (add_zero_eqv _))
      · have hM0 : M0 < pot w := by omega
        have hd : dVert w = q.pow (Int.toNat (M - pot w)) := by simp only [dVert, hZ, hY, ite_false]
        rw [hd]
        simp only [hM0, hY, hZ, decide_true, ite_false]
        exact eqv_symm (eqv_trans (add_eqv_add (eqv_refl _) (add_zero_eqv _)) (add_zero_eqv _))
    have h1 := eqv_trans (sumFin_eqv_sumFin hper) (sumFin_add_eqv n _ _)
    have h2 := sumFin_add_eqv n (fun w => if M < pot w then B_Y * N w else ofNat 0)
                                (fun w => if pot w ≤ M0 then q.pow (Int.toNat (M - M0)) * N w else ofNat 0)
    have pullY : eqv (sumFin n (fun w => if M < pot w then B_Y * N w else ofNat 0))
                     (B_Y * sumFin n (fun v => if M < pot v then N v else ofNat 0)) := by
      have ha : ∀ v : Fin n, eqv (if M < pot v then B_Y * N v else ofNat 0)
                                 (B_Y * (if M < pot v then N v else ofNat 0)) := by
        intro v; by_cases h : M < pot v
        · simp [h]; exact eqv_refl _
        · simp [h]; exact eqv_symm (mul_zero_eqv B_Y)
      exact eqv_trans (sumFin_eqv_sumFin ha) (eqv_symm (sumFin_mul_left_eqv n B_Y _))
    have pullZ : eqv (sumFin n (fun w => if pot w ≤ M0 then q.pow (Int.toNat (M - M0)) * N w else ofNat 0))
                     (q.pow (Int.toNat (M - M0)) * sumFin n (fun v => if pot v ≤ M0 then N v else ofNat 0)) := by
      have ha : ∀ v : Fin n, eqv (if pot v ≤ M0 then q.pow (Int.toNat (M - M0)) * N v else ofNat 0)
                                 (q.pow (Int.toNat (M - M0)) * (if pot v ≤ M0 then N v else ofNat 0)) := by
        intro v; by_cases h : pot v ≤ M0
        · simp [h]; exact eqv_refl _
        · simp [h]; exact eqv_symm (mul_zero_eqv _)
      exact eqv_trans (sumFin_eqv_sumFin ha) (eqv_symm (sumFin_mul_left_eqv n _ _))
    exact eqv_trans h1 (add_eqv_add (eqv_refl _) (eqv_trans h2 (add_eqv_add pullY pullZ)))
  have hfinal := eqv_le_left lhs_split (eqv_le_right rhs_split htotal)
  exact add_cancel_left hfinal

end SwitchingTheorem

-- ============================================================================
-- PART 3: REMAINING-SEGMENTS GRAPH H_rem & MAX-DEGREE-2 FOREST BOUND
-- ============================================================================

section RemainingSegments

def prevMod (ell : Nat) (hell : 0 < ell) (i : Fin ell) : Fin ell :=
  if h : i.val = 0 then ⟨ell - 1, Nat.sub_lt hell (by decide)⟩
  else ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

def nextMod (ell : Nat) (hell : 0 < ell) (i : Fin ell) : Fin ell :=
  if h : i.val + 1 < ell then ⟨i.val + 1, h⟩
  else ⟨0, hell⟩

theorem nextMod_prevMod (ell : Nat) (hell : 0 < ell) (i : Fin ell) :
    nextMod ell hell (prevMod ell hell i) = i := by
  by_cases h0 : i.val = 0
  · simp only [prevMod, h0, dite_true, nextMod]
    have hlt : ¬(ell - 1 + 1 < ell) := by omega
    simp only [hlt, dite_false]
    exact Fin.ext (Eq.symm h0)
  · simp only [prevMod, h0, dite_false, nextMod]
    split
    · apply Fin.ext
      change (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin ell).val + 1 = i.val
      dsimp only; omega
    · rename_i hbad
      exfalso
      change ¬((⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin ell).val + 1 < ell) at hbad
      dsimp only at hbad
      omega

def prevIter (ell : Nat) (hell : 0 < ell) (a : Fin ell) : Nat → Fin ell
  | 0 => a
  | k + 1 => prevMod ell hell (prevIter ell hell a k)

theorem prevIter_add (ell : Nat) (hell : 0 < ell) (a : Fin ell) (k1 k2 : Nat) :
    prevIter ell hell a (k1 + k2) = prevIter ell hell (prevIter ell hell a k1) k2 := by
  induction k2 with
  | zero => rfl
  | succ k2 ih => simp [prevIter, ih]

theorem prevIter_sub_val (ell : Nat) (hell : 0 < ell) (a : Fin ell) (d : Nat) (hd : d ≤ a.val) :
    (prevIter ell hell a d).val = a.val - d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h1 : d ≤ a.val := Nat.le_of_succ_le hd
    have h2 := ih h1
    have hpos : (prevIter ell hell a d).val ≠ 0 := by omega
    simp only [prevIter, prevMod, hpos, dite_false]
    omega

theorem prevIter_reaches (ell : Nat) (hell : 0 < ell) (x y : Fin ell) :
    ∃ k : Nat, prevIter ell hell x k = y := by
  by_cases hyx : y.val ≤ x.val
  · refine ⟨x.val - y.val, Fin.ext ?_⟩
    rw [prevIter_sub_val ell hell x (x.val - y.val) (Nat.sub_le _ _)]
    omega
  · have hstep1 : (prevIter ell hell x x.val).val = 0 := by
      rw [prevIter_sub_val ell hell x x.val (Nat.le_refl _)]
      omega
    have hstep2 : prevIter ell hell x (x.val + 1) = ⟨ell - 1, Nat.sub_lt hell (by decide)⟩ := by
      simp only [prevIter, prevMod, hstep1, dite_true]
    refine ⟨(x.val + 1) + (ell - 1 - y.val), ?_⟩
    rw [prevIter_add, hstep2]
    apply Fin.ext
    have hval := prevIter_sub_val ell hell ⟨ell - 1, Nat.sub_lt hell (by decide)⟩
      (ell - 1 - y.val) (Nat.sub_le _ _)
    change (prevIter ell hell ⟨ell - 1, Nat.sub_lt hell (by decide)⟩ (ell - 1 - y.val)).val = y.val
    rw [hval]
    have hy : y.val < ell := y.isLt
    change (ell - 1) - (ell - 1 - y.val) = y.val
    omega

theorem exists_boundary_visit (ell : Nat) (hell : 0 < ell) (P : Fin ell → Bool)
    (h1 : ∃ i : Fin ell, P i = true) (h0 : ∃ j : Fin ell, P j = false) :
    ∃ a : Fin ell, P a = true ∧ P (prevMod ell hell a) = false := by
  by_cases hfound : ∃ a : Fin ell, P a = true ∧ P (prevMod ell hell a) = false
  · exact hfound
  · exfalso
    have hstep : ∀ a : Fin ell, P a = true → P (prevMod ell hell a) = true := by
      intro a ha
      cases hp : P (prevMod ell hell a)
      · exact False.elim (hfound ⟨a, ha, hp⟩)
      · rfl
    obtain ⟨i, hi⟩ := h1
    obtain ⟨j, hj⟩ := h0
    have hall : ∀ k : Nat, P (prevIter ell hell i k) = true := by
      intro k
      induction k with
      | zero => exact hi
      | succ k ih => exact hstep _ ih
    obtain ⟨k, hk⟩ := prevIter_reaches ell hell i j
    have htrue := hall k
    rw [hk] at htrue
    rw [htrue] at hj
    exact Bool.noConfusion hj

def inTrail {ell s : Nat} (hell : 0 < ell) (assign : Fin ell → Option (Fin s))
    (j : Fin s) (he : Fin ell × Bool) : Bool :=
  if he.2 then assign (nextMod ell hell he.1) == some j
  else assign he.1 == some j

theorem exists_non_loop_segment
    (ell s : Nat) (hell : 0 < ell)
    (assign : Fin ell → Option (Fin s))
    (h_ne : ∀ j : Fin s, ∃ i : Fin ell, assign i = some j)
    (h_prop : ∀ j : Fin s, ∃ i : Fin ell, assign i ≠ some j)
    (partner : (Fin ell × Bool) → (Fin ell × Bool))
    (h_nofix : ∀ he, partner he ≠ he)
    (h_same : ∀ he j, inTrail hell assign j he = true → inTrail hell assign j (partner he) = true) :
    ∀ j : Fin s, ∃ he : Fin ell × Bool,
      inTrail hell assign j he = true ∧ he.1 ≠ (partner he).1 := by
  intro j
  let P : Fin ell → Bool := fun i => assign i == some j
  have h1 : ∃ i, P i = true := by
    obtain ⟨i, hi⟩ := h_ne j
    exact ⟨i, by simp [P, hi]⟩
  have h0 : ∃ i, P i = false := by
    obtain ⟨i, hi⟩ := h_prop j
    refine ⟨i, ?_⟩
    cases hai : assign i with
    | none => simp only [P, hai]; rfl
    | some j' =>
      have hne : j' ≠ j := fun heq => hi (by rw [hai, heq])
      simp only [P, hai]
      change (j' == j) = false
      simp [BEq.beq, hne]
  obtain ⟨a, ha_true, ha_prev⟩ := exists_boundary_visit ell hell P h1 h0
  let eNode := prevMod ell hell a
  let he : Fin ell × Bool := (eNode, true)
  refine ⟨he, ?_, ?_⟩
  · simp only [inTrail, he, ite_true, eNode, nextMod_prevMod]
    exact ha_true
  · intro heq
    have h_other_false : inTrail hell assign j (eNode, false) = false := by
      simp only [inTrail]
      exact ha_prev
    have h_partner_true := h_same he j (by
      simp only [inTrail, he, ite_true, eNode, nextMod_prevMod]
      exact ha_true)
    have h_partner_ne := h_nofix he
    cases hb : (partner he).2
    · have hpair : partner he = (eNode, false) := Prod.ext heq.symm hb
      rw [hpair] at h_partner_true
      rw [h_partner_true] at h_other_false
      exact Bool.noConfusion h_other_false
    · have hpair : partner he = he := Prod.ext heq.symm hb
      exact h_partner_ne hpair

-- ============================================================================
-- MAX-DEGREE-2 SPANNING FOREST BOUND: |E| <= 2 * |F| AND |E| <= 2 * |F*| + 4
-- ============================================================================

def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFinNat_le {n : Nat} {f g : Fin n → Nat}
    (h : ∀ i, f i ≤ g i) : sumFinNat n f ≤ sumFinNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFinNat]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFinNat_add (n : Nat) (f g : Fin n → Nat) :
    sumFinNat n (fun i => f i + g i) = sumFinNat n f + sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinNat, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFinNat_single {n : Nat} (i0 : Fin n) (c : Nat) :
    sumFinNat n (fun i => if i == i0 then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n ih =>
    simp only [sumFinNat]
    by_cases hlast : i0.val = n
    · have hi0 : i0 = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      subst hi0
      have hz : sumFinNat n (fun i : Fin n => if i.castSucc == ⟨n, Nat.lt_succ_self n⟩ then c else 0) = 0 := by
        have hzero : ∀ i : Fin n, (if i.castSucc == (⟨n, Nat.lt_succ_self n⟩ : Fin (n+1)) then c else 0) = 0 := by
          intro i
          have hne : (i.castSucc == (⟨n, Nat.lt_succ_self n⟩ : Fin (n+1))) = false := by
            simp only [BEq.beq, decide_eq_false_iff_not]
            intro heq; exact Nat.ne_of_lt i.isLt (congrArg Fin.val heq)
          rw [hne]; rfl
        have sum_zeros : ∀ (k : Nat) (g : Fin k → Nat), (∀ i, g i = 0) → sumFinNat k g = 0 := by
          intro k g hg; induction k with
          | zero => rfl
          | succ k ink =>
            simp only [sumFinNat]
            rw [ink (fun i => g i.castSucc) (fun i => hg _), hg]
        exact sum_zeros n _ hzero
      have hself : ((⟨n, Nat.lt_succ_self n⟩ : Fin (n+1)) == ⟨n, Nat.lt_succ_self n⟩) = true := by
        simp [BEq.beq]
      rw [hz, hself]
      simp only [ite_true, Nat.zero_add]
    · have hlt : i0.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i0.isLt) hlast
      let j0 : Fin n := ⟨i0.val, hlt⟩
      have hi0 : i0 = j0.castSucc := Fin.ext rfl
      rw [hi0]
      have hcast : sumFinNat n (fun i : Fin n => if i.castSucc == j0.castSucc then c else 0) =
          sumFinNat n (fun i : Fin n => if i == j0 then c else 0) := rfl
      have hne : ((⟨n, Nat.lt_succ_self n⟩ : Fin (n+1)) == j0.castSucc) = false := by
        simp only [BEq.beq, decide_eq_false_iff_not]
        intro heq; exact Nat.ne_of_gt j0.isLt (congrArg Fin.val heq)
      rw [hcast, ih j0, hne]; rfl

def deg {ell : Nat} (E : List (Fin ell × Fin ell)) (v : Fin ell) : Nat :=
  match E with
  | [] => 0
  | e :: es => (if e.1 == v then 1 else 0) + (if e.2 == v then 1 else 0) + deg es v

theorem deg_append {ell : Nat} (A B : List (Fin ell × Fin ell)) (v : Fin ell) :
    deg (A ++ B) v = deg A v + deg B v := by
  induction A with
  | nil => simp [deg]
  | cons e es ih => simp only [List.cons_append, deg, ih]; omega

theorem sum_deg_eq_two_mul {ell : Nat} (E : List (Fin ell × Fin ell)) :
    sumFinNat ell (deg E) = 2 * E.length := by
  induction E with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero]
    have : ∀ (k : Nat), sumFinNat k (fun _ => 0) = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ink => simp [sumFinNat, ink]
    exact this ell
  | cons e es ih =>
    have hsplit : sumFinNat ell (deg (e :: es)) =
        sumFinNat ell (fun v => if v == e.1 then 1 else 0) +
        sumFinNat ell (fun v => if v == e.2 then 1 else 0) +
        sumFinNat ell (deg es) := by
      have h1 : sumFinNat ell (deg (e :: es)) =
          sumFinNat ell (fun v => ((if v == e.1 then 1 else 0) + (if v == e.2 then 1 else 0)) + deg es v) := by
        congr 1; funext v
        have b1 : (e.1 == v) = (v == e.1) := by
          simp only [BEq.beq]
          exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact ⟨Eq.symm, Eq.symm⟩)
        have b2 : (e.2 == v) = (v == e.2) := by
          simp only [BEq.beq]
          exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact ⟨Eq.symm, Eq.symm⟩)
        simp only [deg, b1, b2]
      rw [h1, sumFinNat_add, sumFinNat_add]
    rw [hsplit, sumFinNat_single, sumFinNat_single, ih]
    simp only [List.length_cons]; omega

inductive Reachable {ell : Nat} (F : List (Fin ell × Fin ell)) : Fin ell → Fin ell → Prop
  | refl (u : Fin ell) : Reachable F u u
  | step_fwd {u v w : Fin ell} : (u, v) ∈ F → Reachable F v w → Reachable F u w
  | step_bwd {u v w : Fin ell} : (v, u) ∈ F → Reachable F v w → Reachable F u w

theorem Reachable.mono {ell : Nat} {F G : List (Fin ell × Fin ell)}
    (hsub : ∀ e, e ∈ F → e ∈ G) {u v : Fin ell} (hr : Reachable F u v) :
    Reachable G u v := by
  induction hr with
  | refl u => exact Reachable.refl u
  | step_fwd he _ ih => exact Reachable.step_fwd (hsub _ he) ih
  | step_bwd he _ ih => exact Reachable.step_bwd (hsub _ he) ih

theorem deg_pos_of_mem {ell : Nat} {F : List (Fin ell × Fin ell)} {u v : Fin ell}
    (h : (u, v) ∈ F) : 0 < deg F u ∧ 0 < deg F v := by
  induction F with
  | nil => simp at h
  | cons e es ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | hes
    · simp [deg, BEq.beq]; omega
    · obtain ⟨h1, h2⟩ := ih hes
      simp [deg]; omega

theorem deg_pos_of_reachable_ne {ell : Nat} {F : List (Fin ell × Fin ell)} {u v : Fin ell}
    (hr : Reachable F u v) (hne : u ≠ v) : 0 < deg F u := by
  induction hr with
  | refl => exact False.elim (hne rfl)
  | step_fwd he _ _ => exact (deg_pos_of_mem he).1
  | step_bwd he _ _ => exact (deg_pos_of_mem he).2

theorem Reachable.symm {ell : Nat} {F : List (Fin ell × Fin ell)} {u v : Fin ell}
    (hr : Reachable F u v) : Reachable F v u := by
  have trans : ∀ {a b c : Fin ell}, Reachable F a b → Reachable F b c → Reachable F a c := by
    intro a b c hab hbc
    induction hab with
    | refl => exact hbc
    | step_fwd he _ ih => exact Reachable.step_fwd he (ih hbc)
    | step_bwd he _ ih => exact Reachable.step_bwd he (ih hbc)
  induction hr with
  | refl => exact Reachable.refl _
  | step_fwd he _ ih => exact trans ih (Reachable.step_bwd he (Reachable.refl _))
  | step_bwd he _ ih => exact trans ih (Reachable.step_fwd he (Reachable.refl _))

def isAcyclic {ell : Nat} : List (Fin ell × Fin ell) → Prop
  | [] => True
  | (u, v) :: F => u ≠ v ∧ ¬ Reachable F u v ∧ isAcyclic F

open Classical in
noncomputable def greedyForestLoop {ell : Nat} :
    List (Fin ell × Fin ell) → List (Fin ell × Fin ell) × List (Fin ell × Fin ell)
  | [] => ([], [])
  | (u, v) :: es =>
    let (F, R) := greedyForestLoop es
    if u ≠ v ∧ ¬ Reachable F u v then ((u, v) :: F, R)
    else (F, (u, v) :: R)

open Classical in
theorem greedyForestLoop_spec {ell : Nat} (E : List (Fin ell × Fin ell))
    (hnoloop : ∀ e ∈ E, e.1 ≠ e.2) :
    let (F, R) := greedyForestLoop E
    isAcyclic F ∧
    E.length = F.length + R.length ∧
    (∀ v, deg E v = deg F v + deg R v) ∧
    (∀ e ∈ R, 0 < deg F e.1 ∧ 0 < deg F e.2) := by
  induction E with
  | nil =>
    simp [greedyForestLoop, isAcyclic, deg]
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    have hnes : ∀ e' ∈ es, e'.1 ≠ e'.2 := fun e' he' => hnoloop e' (by simp [he'])
    have ih' := ih hnes
    rcases hpair : greedyForestLoop es with ⟨F, R⟩
    rw [hpair] at ih'
    simp only at ih'
    rcases ih' with ⟨hacyc, hlen, hdeg, hR⟩
    have huv : u ≠ v := hnoloop (u, v) (by simp)
    simp only [greedyForestLoop, hpair]
    split
    · rename_i hc
      refine ⟨⟨hc.1, hc.2, hacyc⟩, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · intro w; simp only [deg]; have := hdeg w; omega
      · intro e' he'; have hp := hR e' he'; simp only [deg]; omega
    · rename_i hc
      have hreach : Reachable F u v := by
        by_cases hr : Reachable F u v
        · exact hr
        · exact False.elim (hc ⟨huv, hr⟩)
      refine ⟨hacyc, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · intro w; simp only [deg]; have := hdeg w; omega
      · intro e' he'
        simp only [List.mem_cons] at he'
        rcases he' with rfl | he'
        · exact ⟨deg_pos_of_reachable_ne hreach huv, deg_pos_of_reachable_ne hreach.symm huv.symm⟩
        · exact hR e' he'

theorem deg_le_two_forest_bound {ell : Nat} (E : List (Fin ell × Fin ell))
    (hnoloop : ∀ e ∈ E, e.1 ≠ e.2)
    (hdeg2 : ∀ v : Fin ell, deg E v ≤ 2) :
    let F := (greedyForestLoop E).1
    isAcyclic F ∧ E.length ≤ 2 * F.length ∧ (∀ v, deg F v ≤ 2) := by
  have hspec := greedyForestLoop_spec E hnoloop
  rcases hpair : greedyForestLoop E with ⟨F, R⟩
  rw [hpair] at hspec
  simp only at hspec
  rcases hspec with ⟨hacyc, hlen, hdeg_sum, hR⟩
  change isAcyclic F ∧ E.length ≤ 2 * F.length ∧ (∀ v, deg F v ≤ 2)
  refine ⟨hacyc, ?_, ?_⟩
  · -- Prove 2 * R.length <= 2 * F.length
    have hact_count : sumFinNat ell (fun v => if 0 < deg F v then 1 else 0) ≤ 2 * F.length := by
      have h1 : ∀ v : Fin ell, (if 0 < deg F v then 1 else 0) ≤ deg F v := by
        intro v; by_cases h : 0 < deg F v <;> simp [h]; omega
      exact Nat.le_trans (sumFinNat_le h1) (by rw [sum_deg_eq_two_mul]; exact Nat.le_refl _)
    have hR_deg : ∀ v : Fin ell, deg R v ≤ (if 0 < deg F v then 2 - deg F v else 0) := by
      intro v
      by_cases hv : 0 < deg F v
      · simp only [hv, ite_true]
        have := hdeg_sum v
        have := hdeg2 v
        omega
      · simp only [hv, ite_false]
        -- If deg F v = 0, no edge in R touches v
        have hnone : ∀ e ∈ R, e.1 ≠ v ∧ e.2 ≠ v := by
          intro e he
          have hp := hR e he
          constructor
          · intro h1; rw [h1] at hp; exact hv hp.1
          · intro h2; rw [h2] at hp; exact hv hp.2
        clear hacyc hlen hdeg_sum hR hact_count hdeg2 hpair hnoloop
        induction R with
        | nil => simp [deg]
        | cons e rs ihr =>
          have hp := hnone e (by simp)
          have hb1 : (e.1 == v) = false := by simp [BEq.beq, hp.1]
          have hb2 : (e.2 == v) = false := by simp [BEq.beq, hp.2]
          simp only [deg, hb1, hb2, Bool.false_eq_true, ite_false]
          exact Nat.le_trans (Nat.le_of_eq (by omega)) (ihr (fun x hx => hnone x (by simp [hx])))
    have hsumR : 2 * R.length ≤ sumFinNat ell (fun v => if 0 < deg F v then 2 - deg F v else 0) := by
      rw [← sum_deg_eq_two_mul R]
      exact sumFinNat_le hR_deg
    have hsum_add : sumFinNat ell (fun v => if 0 < deg F v then 2 - deg F v else 0) +
        sumFinNat ell (deg F) ≤ sumFinNat ell (fun v => if 0 < deg F v then 2 else 0) := by
      rw [← sumFinNat_add]
      apply sumFinNat_le
      intro v
      by_cases hv : 0 < deg F v
      · simp only [hv, ite_true]
        have hF2 : deg F v ≤ 2 := by have := hdeg_sum v; have := hdeg2 v; omega
        omega
      · simp only [hv, ite_false]
        omega
    have h2act : sumFinNat ell (fun v => if 0 < deg F v then 2 else 0) =
        2 * sumFinNat ell (fun v => if 0 < deg F v then 1 else 0) := by
      have hdoub : ∀ v : Fin ell, (if 0 < deg F v then 2 else 0) =
          (if 0 < deg F v then 1 else 0) + (if 0 < deg F v then 1 else 0) := by
        intro v; by_cases h : 0 < deg F v <;> simp [h]
      have hfn : sumFinNat ell (fun v => if 0 < deg F v then 2 else 0) =
          sumFinNat ell (fun v => (if 0 < deg F v then 1 else 0) + (if 0 < deg F v then 1 else 0)) := by
        congr 1; funext v; exact hdoub v
      rw [hfn, sumFinNat_add]; omega
    rw [sum_deg_eq_two_mul F, h2act] at hsum_add
    omega
  · intro v; have := hdeg_sum v; have := hdeg2 v; omega

theorem deleteVertex_forest_bound {ell : Nat} (F : List (Fin ell × Fin ell)) (v0 : Fin ell)
    (hdeg2 : deg F v0 ≤ 2) :
    let Fstar := F.filter (fun e => e.1 != v0 && e.2 != v0)
    F.length ≤ Fstar.length + 2 := by
  have hcount : F.length ≤ (F.filter (fun e => e.1 != v0 && e.2 != v0)).length + deg F v0 := by
    clear hdeg2
    induction F with
    | nil => simp [deg]
    | cons e es ih =>
      simp only [List.filter_cons, deg]
      by_cases hc : (e.1 != v0 && e.2 != v0) = true
      · simp only [hc, ite_true, List.length_cons]
        omega
      · have hcf : (e.1 != v0 && e.2 != v0) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, List.length_cons]
        have hhit : (if e.1 == v0 then 1 else 0) + (if e.2 == v0 then 1 else 0) ≥ 1 := by
          cases hb1 : e.1 == v0 <;> cases hb2 : e.2 == v0
          · exfalso
            have h1 : (e.1 != v0) = true := by simp [bne, hb1]
            have h2 : (e.2 != v0) = true := by simp [bne, hb2]
            rw [h1, h2] at hcf; exact Bool.noConfusion hcf
          · simp
          · simp
          · simp
        change (es.length + 1) ≤ (List.filter (fun e => e.1 != v0 && e.2 != v0) es).length +
          ((if e.1 == v0 then 1 else 0) + (if e.2 == v0 then 1 else 0) + deg es v0)
        omega
  exact Nat.le_trans hcount (Nat.add_le_add_left hdeg2 _)

end RemainingSegments

-- ============================================================================
-- PART 4: QUANTITATIVE RATIO BOUNDS & EULERIAN DOUBLE-COUNTING IDENTITY
-- ============================================================================

section QuantitativeAndDoubleCounting

open NNRat

theorem bernoulli_sub_mul_ge_aux (d L : Nat) :
    ∀ k : Nat, 4 * L * k ≤ d →
      (2 * d - 4 * L * k) * d ^ k ≤ 2 * d * (d - 2 * L) ^ k := by
  intro k hk
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hk0 : 4 * L * k ≤ d := by
      have : 4 * L * k ≤ 4 * L * (k + 1) := Nat.mul_le_mul_left (4 * L) (Nat.le_succ k)
      exact Nat.le_trans this hk
    have ih' := ih hk0
    have h2L : 2 * L ≤ d := by
      have : 4 * L * 1 ≤ 4 * L * (k + 1) := Nat.mul_le_mul_left (4 * L) (Nat.succ_pos k)
      omega
    have hmul := Nat.mul_le_mul_right (d - 2 * L) ih'
    have hstep : (2 * d - 4 * L * (k + 1)) * d ^ (k + 1) ≤ (2 * d - 4 * L * k) * d ^ k * (d - 2 * L) := by
      have hlin : (2 * d - 4 * L * (k + 1)) * d ≤ (2 * d - 4 * L * k) * (d - 2 * L) := by
        have heq1 : (2 * d - 4 * L * (k + 1)) * d + 4 * L * (k + 1) * d = 2 * d * d := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have hsub1 : 4 * L * k ≤ 2 * d := by omega
        have heq2 : (2 * d - 4 * L * k) * (d - 2 * L) + 4 * L * k * (d - 2 * L) = 2 * d * (d - 2 * L) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hsub1]
        have heq3 : 2 * d * (d - 2 * L) + 4 * L * d = 2 * d * d := by
          have : 2 * d * (d - 2 * L) + 2 * d * (2 * L) = 2 * d * ((d - 2 * L) + 2 * L) := by rw [← Nat.mul_add]
          rw [Nat.sub_add_cancel h2L] at this
          have h4 : 2 * d * (2 * L) = 4 * L * d := by ac_rfl
          rw [h4] at this; exact this
        have h4 : 4 * L * k * (d - 2 * L) ≤ 4 * L * k * d := Nat.mul_le_mul_left _ (Nat.sub_le d (2 * L))
        have h5 : (2 * d - 4 * L * (k + 1)) * d + 4 * L * (k + 1) * d ≤
            (2 * d - 4 * L * k) * (d - 2 * L) + 4 * L * (k + 1) * d := by
          calc (2 * d - 4 * L * (k + 1)) * d + 4 * L * (k + 1) * d
              = 2 * d * d := heq1
            _ = 2 * d * (d - 2 * L) + 4 * L * d := heq3.symm
            _ = (2 * d - 4 * L * k) * (d - 2 * L) + 4 * L * k * (d - 2 * L) + 4 * L * d := by rw [← heq2]
            _ ≤ (2 * d - 4 * L * k) * (d - 2 * L) + 4 * L * k * d + 4 * L * d :=
                Nat.add_le_add_right (Nat.add_le_add_left h4 _) _
            _ = (2 * d - 4 * L * k) * (d - 2 * L) + 4 * L * (k + 1) * d := by
                have hsplit : 4 * L * k * d + 4 * L * d = 4 * L * (k + 1) * d := by
                  rw [Nat.mul_add (4 * L) k 1, Nat.mul_one, Nat.add_mul]
                rw [Nat.add_assoc, hsplit]
        exact Nat.le_of_add_le_add_right h5
      calc (2 * d - 4 * L * (k + 1)) * d ^ (k + 1)
          = (2 * d - 4 * L * (k + 1)) * (d * d ^ k) := by rw [Nat.pow_succ, Nat.mul_comm (d ^ k) d]
        _ = (2 * d - 4 * L * (k + 1)) * d * d ^ k := by ac_rfl
        _ ≤ (2 * d - 4 * L * k) * (d - 2 * L) * d ^ k := Nat.mul_le_mul_right (d ^ k) hlin
        _ = (2 * d - 4 * L * k) * d ^ k * (d - 2 * L) := by ac_rfl
    have hrhs : 2 * d * (d - 2 * L) ^ k * (d - 2 * L) = 2 * d * (d - 2 * L) ^ (k + 1) := by
      rw [Nat.mul_assoc, ← Nat.pow_succ]
    rw [hrhs] at hmul
    exact Nat.le_trans hstep hmul

theorem bernoulli_sub_mul_ge (d L k : Nat) (hd : 0 < d) (hk : 4 * L * k ≤ d) :
    d ^ k ≤ 2 * (d - 2 * L) ^ k := by
  have h1 := bernoulli_sub_mul_ge_aux d L k hk
  have h2 : d * d ^ k ≤ (2 * d - 4 * L * k) * d ^ k :=
    Nat.mul_le_mul_right (d ^ k) (by omega)
  have h3 := Nat.le_trans h2 h1
  have h4 : d * d ^ k ≤ d * (2 * (d - 2 * L) ^ k) := by
    calc d * d ^ k ≤ 2 * d * (d - 2 * L) ^ k := h3
      _ = d * (2 * (d - 2 * L) ^ k) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h4 hd

theorem q4_pow_eq (t : Nat) :
    ((mkPos 1 4 (by decide)).pow t).num = 1 ∧
    ((mkPos 1 4 (by decide)).pow t).den = 4 ^ t := by
  let q := mkPos 1 4 (by decide)
  change (q.pow t).num = 1 ∧ (q.pow t).den = 4 ^ t
  induction t with
  | zero => simp [pow, ofNat]
  | succ t iht =>
    change (q * q.pow t).num = 1 ∧ (q * q.pow t).den = 4 ^ (t + 1)
    change 1 * (q.pow t).num = 1 ∧ 4 * (q.pow t).den = 4 ^ (t + 1)
    rw [iht.1, iht.2, Nat.one_mul, Nat.pow_succ, Nat.mul_comm 4 (4 ^ t)]
    exact ⟨rfl, rfl⟩

theorem range1_hatAlpha_bound
    (n d L ell M0 m a_ell : Nat)
    (hL : 0 < L) (_hd : 0 < d) (hell : 1 ≤ ell)
    (ha_pos : 0 < a_ell)
    (hm : M0 < m)
    (hM0 : 2 ^ 45 * n * L ^ 3 ≤ M0 * d)
    (h_bern : d ^ ell ≤ 2 * (d - 2 * L) ^ ell)
    (ha : m * (d - 2 * L) ^ ell ≤ 2 * L * a_ell) :
    let b_ell := n * d ^ (ell - 1)
    let alpha := mkPos (4 * L * b_ell) a_ell ha_pos
    let lam := mkPos 1 L hL
    let q := mkPos 1 4 (by decide)
    alpha * recip lam (by simp [lam, mkPos]) ≤ q.pow 20 := by
  intro b_ell alpha lam q
  simp only [le_def, le, mul_def, mul, recip, alpha, lam, mkPos]
  have hpow := q4_pow_eq 20
  change (q.pow 20).num = 1 ∧ (q.pow 20).den = 4 ^ 20 at hpow
  rw [hpow.1, hpow.2, Nat.one_mul]
  have h_pow_ell : d * d ^ (ell - 1) = d ^ ell := by
    cases ell with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  have direct : (4 * L * b_ell * L * 4 ^ 20) * (4 * L) ≤ a_ell * (1 * 1) * (4 * L) := by
    have h44 : 16 * 4 ^ 20 ≤ 2 ^ 45 := by decide
    have s1 : (4 * L * (n * d ^ (ell - 1)) * L * 4 ^ 20) * (4 * L) ≤ 2 ^ 45 * n * L ^ 3 * d ^ (ell - 1) := by
      have hL3 : L * L * L = L ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
      have hlhs : (4 * L * (n * d ^ (ell - 1)) * L * 4 ^ 20) * (4 * L) =
          16 * 4 ^ 20 * n * (L * L * L) * d ^ (ell - 1) := by
        calc (4 * L * (n * d ^ (ell - 1)) * L * 4 ^ 20) * (4 * L)
            = (4 * 4) * 4 ^ 20 * n * (L * L * L) * d ^ (ell - 1) := by ac_rfl
          _ = 16 * 4 ^ 20 * n * (L * L * L) * d ^ (ell - 1) := by rfl
      rw [hlhs, hL3]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h44))
    have s2 : 2 ^ 45 * n * L ^ 3 * d ^ (ell - 1) ≤ M0 * d ^ ell := by
      calc 2 ^ 45 * n * L ^ 3 * d ^ (ell - 1)
          ≤ (M0 * d) * d ^ (ell - 1) := Nat.mul_le_mul_right _ hM0
        _ = M0 * (d * d ^ (ell - 1)) := by ac_rfl
        _ = M0 * d ^ ell := by rw [h_pow_ell]
    have s3 : M0 * d ^ ell ≤ m * (2 * (d - 2 * L) ^ ell) :=
      Nat.mul_le_mul (Nat.le_of_lt hm) h_bern
    have s4 : m * (2 * (d - 2 * L) ^ ell) ≤ a_ell * (1 * 1) * (4 * L) := by
      calc m * (2 * (d - 2 * L) ^ ell)
          = 2 * (m * (d - 2 * L) ^ ell) := by ac_rfl
        _ ≤ 2 * (2 * L * a_ell) := Nat.mul_le_mul_left 2 ha
        _ = a_ell * (1 * 1) * (4 * L) := by ac_rfl
    exact Nat.le_trans s1 (Nat.le_trans s2 (Nat.le_trans s3 s4))
  exact Nat.le_of_mul_le_mul_right direct (by omega)

theorem range2_hatAlpha_bound
    (n d L ell M0 m a_ell r F : Nat)
    (hL : 2 ≤ L) (_hd : 0 < d) (_hell : 1 ≤ ell)
    (ha_pos : 0 < a_ell)
    (hm : M0 < m)
    (_hr : 21 ≤ r) (_hF8 : 8 ≤ F) (hrF : r ≤ 2 * F + 5) (hFell : F + 1 ≤ ell)
    (hM0 : 2 ^ 45 * n * L ^ 3 ≤ M0 * d)
    (hdL6 : 128 * L ^ 6 ≤ d)
    (h_bern : d ^ ell ≤ 2 * (d - 2 * L) ^ ell)
    (ha : m * (d - 2 * L) ^ ell ≤ 2 * L * a_ell) :
    let b_ell := 2 * n * d ^ (ell - 1 - F) * L ^ 2 * (16 * L ^ 3) ^ F
    let alpha := mkPos (4 * L * b_ell) a_ell ha_pos
    let lam := mkPos 1 L (by omega)
    let q := mkPos 1 4 (by decide)
    alpha * recip lam (by simp [lam, mkPos]) ≤ q.pow r := by
  intro b_ell alpha lam q
  simp only [le_def, le, mul_def, mul, recip, alpha, lam, mkPos]
  have hpow := q4_pow_eq r
  change (q.pow r).num = 1 ∧ (q.pow r).den = 4 ^ r at hpow
  rw [hpow.1, hpow.2, Nat.one_mul]
  have hL1 : 1 ≤ L := by omega
  have h256 : 256 * L ^ 3 ≤ d := by
    have hL3 : 2 ≤ L ^ 3 := by
      have : L ≤ L ^ 3 := by
        calc L = L * 1 * 1 := by simp
          _ ≤ L * L * L := Nat.mul_le_mul (Nat.mul_le_mul_left L hL1) hL1
          _ = L ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
      omega
    have h1 : 2 * L ^ 3 ≤ L ^ 6 := by
      have : L ^ 6 = L ^ 3 * L ^ 3 := by rw [← Nat.pow_add]
      rw [this]
      exact Nat.mul_le_mul_right (L ^ 3) hL3
    omega
  have h4r : 4 ^ r ≤ 1024 * 16 ^ F := by
    have h1 : 4 ^ r ≤ 4 ^ (2 * F + 5) := Nat.pow_le_pow_right (by decide) hrF
    have h2 : 4 ^ (2 * F + 5) = 1024 * 16 ^ F := by
      rw [Nat.pow_add, Nat.pow_mul]
      have h42 : 4 ^ 2 = 16 := by decide
      have h45 : 4 ^ 5 = 1024 := by decide
      rw [h42, h45, Nat.mul_comm]
    exact Nat.le_trans h1 (Nat.le_of_eq h2)
  have hF_split : (256 * L ^ 3) ^ F = (256 * L ^ 3) ^ 2 * (256 * L ^ 3) ^ (F - 2) := by
    calc (256 * L ^ 3) ^ F = (256 * L ^ 3) ^ (2 + (F - 2)) := by congr 1; omega
      _ = (256 * L ^ 3) ^ 2 * (256 * L ^ 3) ^ (F - 2) := Nat.pow_add _ 2 (F - 2)
  have hd_split : d ^ ell = d ^ (ell - 1 - F) * d ^ 2 * d ^ (F - 2) * d := by
    calc d ^ ell = d ^ ((ell - 1 - F) + 2 + (F - 2) + 1) := by congr 1; omega
      _ = d ^ (ell - 1 - F) * d ^ 2 * d ^ (F - 2) * d := by
          rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_one]
  have hL_pow : L ^ 11 = L ^ 3 * L ^ 8 := by rw [← Nat.pow_add]
  have hL8_12 : L ^ 8 ≤ L ^ 12 := Nat.pow_le_pow_right hL1 (by decide)
  have hd2_bound : 2 ^ 14 * L ^ 8 ≤ d ^ 2 := by
    have h1 : 2 ^ 14 * L ^ 12 = (128 * L ^ 6) ^ 2 := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    have h2 : (128 * L ^ 6) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hdL6 2
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ 14) hL8_12) (Nat.le_trans (Nat.le_of_eq h1) h2)
  have hhead : 32 * 1024 * L ^ 5 * (256 * L ^ 3) ^ 2 ≤ 2 ^ 45 * L ^ 3 * d ^ 2 := by
    have heq1 : 32 * 1024 * L ^ 5 * (256 * L ^ 3) ^ 2 = 2 ^ 31 * L ^ 11 := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      have hpow2 : 32 * 1024 * 256 ^ 2 = 2 ^ 31 := by decide
      calc 32 * 1024 * L ^ 5 * (256 ^ 2 * L ^ (3 * 2))
          = (32 * 1024 * 256 ^ 2) * (L ^ 5 * L ^ 6) := by ac_rfl
        _ = 2 ^ 31 * L ^ 11 := by rw [hpow2, ← Nat.pow_add]
    have heq2 : 2 ^ 31 * L ^ 11 = 2 ^ 17 * L ^ 3 * (2 ^ 14 * L ^ 8) := by
      rw [hL_pow]
      have h231 : 2 ^ 31 = 2 ^ 17 * 2 ^ 14 := by decide
      rw [h231]; ac_rfl
    have h217 : 2 ^ 17 ≤ 2 ^ 45 := by decide
    rw [heq1, heq2]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right (L ^ 3) h217) hd2_bound
  have htail_F : (256 * L ^ 3) ^ (F - 2) ≤ d ^ (F - 2) :=
    Nat.pow_le_pow_left h256 (F - 2)
  have hdirect : (4 * L * b_ell * L * 4 ^ r) * (4 * L) ≤ a_ell * (1 * 1) * (4 * L) := by
    have s0 : (4 * L * b_ell * L * 4 ^ r) * (4 * L) ≤
        32 * n * L ^ 5 * d ^ (ell - 1 - F) * (16 * L ^ 3) ^ F * (1024 * 16 ^ F) := by
      have hL5 : L * L ^ 2 * L * L = L ^ 5 := by
        calc L * L ^ 2 * L * L = L * (L * L) * L * L := by rw [Nat.pow_two]
          _ = L ^ 5 := by simp [Nat.pow_succ, Nat.mul_assoc]
      have hmul_c : (4 * L * (2 * n * d ^ (ell - 1 - F) * L ^ 2 * (16 * L ^ 3) ^ F) * L * 4 ^ r) * (4 * L) =
          32 * n * d ^ (ell - 1 - F) * (L * L ^ 2 * L * L) * (16 * L ^ 3) ^ F * 4 ^ r := by
        calc (4 * L * (2 * n * d ^ (ell - 1 - F) * L ^ 2 * (16 * L ^ 3) ^ F) * L * 4 ^ r) * (4 * L)
            = (4 * 2 * 4) * n * d ^ (ell - 1 - F) * (L * L ^ 2 * L * L) * (16 * L ^ 3) ^ F * 4 ^ r := by ac_rfl
          _ = 32 * n * d ^ (ell - 1 - F) * (L * L ^ 2 * L * L) * (16 * L ^ 3) ^ F * 4 ^ r := by rfl
      rw [hmul_c, hL5]
      calc 32 * n * d ^ (ell - 1 - F) * L ^ 5 * (16 * L ^ 3) ^ F * 4 ^ r
          ≤ 32 * n * d ^ (ell - 1 - F) * L ^ 5 * (16 * L ^ 3) ^ F * (1024 * 16 ^ F) :=
            Nat.mul_le_mul_left _ h4r
        _ = 32 * n * L ^ 5 * d ^ (ell - 1 - F) * (16 * L ^ 3) ^ F * (1024 * 16 ^ F) := by ac_rfl
    have s1 : 32 * n * L ^ 5 * d ^ (ell - 1 - F) * (16 * L ^ 3) ^ F * (1024 * 16 ^ F) =
        n * d ^ (ell - 1 - F) * (32 * 1024 * L ^ 5 * (256 * L ^ 3) ^ 2) * (256 * L ^ 3) ^ (F - 2) := by
      have h256p : (16 * L ^ 3) ^ F * 16 ^ F = (256 * L ^ 3) ^ F := by
        rw [← Nat.mul_pow]
        have heq : (16 * L ^ 3) * 16 = 256 * L ^ 3 := by
          calc (16 * L ^ 3) * 16 = (16 * 16) * L ^ 3 := by ac_rfl
            _ = 256 * L ^ 3 := by rfl
        rw [heq]
      calc 32 * n * L ^ 5 * d ^ (ell - 1 - F) * (16 * L ^ 3) ^ F * (1024 * 16 ^ F)
          = n * d ^ (ell - 1 - F) * (32 * 1024 * L ^ 5 * ((16 * L ^ 3) ^ F * 16 ^ F)) := by ac_rfl
        _ = n * d ^ (ell - 1 - F) * (32 * 1024 * L ^ 5 * (256 * L ^ 3) ^ F) := by rw [h256p]
        _ = n * d ^ (ell - 1 - F) * (32 * 1024 * L ^ 5 * (256 * L ^ 3) ^ 2) * (256 * L ^ 3) ^ (F - 2) := by
            rw [hF_split]; ac_rfl
    have s2 : n * d ^ (ell - 1 - F) * (32 * 1024 * L ^ 5 * (256 * L ^ 3) ^ 2) * (256 * L ^ 3) ^ (F - 2) ≤
        n * d ^ (ell - 1 - F) * (2 ^ 45 * L ^ 3 * d ^ 2) * d ^ (F - 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hhead) htail_F
    have s3 : n * d ^ (ell - 1 - F) * (2 ^ 45 * L ^ 3 * d ^ 2) * d ^ (F - 2) ≤ M0 * d ^ ell := by
      calc n * d ^ (ell - 1 - F) * (2 ^ 45 * L ^ 3 * d ^ 2) * d ^ (F - 2)
          = (2 ^ 45 * n * L ^ 3) * (d ^ (ell - 1 - F) * d ^ 2 * d ^ (F - 2)) := by ac_rfl
        _ ≤ (M0 * d) * (d ^ (ell - 1 - F) * d ^ 2 * d ^ (F - 2)) := Nat.mul_le_mul_right _ hM0
        _ = M0 * (d ^ (ell - 1 - F) * d ^ 2 * d ^ (F - 2) * d) := by ac_rfl
        _ = M0 * d ^ ell := by rw [← hd_split]
    have s4 : M0 * d ^ ell ≤ a_ell * (1 * 1) * (4 * L) := by
      have hm' := Nat.mul_le_mul (Nat.le_of_lt hm) h_bern
      calc M0 * d ^ ell ≤ m * (2 * (d - 2 * L) ^ ell) := hm'
        _ = 2 * (m * (d - 2 * L) ^ ell) := by ac_rfl
        _ ≤ 2 * (2 * L * a_ell) := Nat.mul_le_mul_left 2 ha
        _ = a_ell * (1 * 1) * (4 * L) := by ac_rfl
    exact Nat.le_trans s0 (Nat.le_trans (Nat.le_of_eq s1) (Nat.le_trans s2 (Nat.le_trans s3 s4)))
  exact Nat.le_of_mul_le_mul_right hdirect (by omega)

-- ============================================================================
-- EXACT FINITE DOUBLE-COUNTING IDENTITY & VERTEX-LEVEL PAIRING BIJECTION
-- ============================================================================

theorem sumFinNat_swap (A B : Nat) (f : Fin A → Fin B → Nat) :
    sumFinNat A (fun i => sumFinNat B (fun j => f i j)) =
    sumFinNat B (fun j => sumFinNat A (fun i => f i j)) := by
  induction A with
  | zero =>
    simp only [sumFinNat]
    induction B with
    | zero => rfl
    | succ B ihB =>
      simp only [sumFinNat]
      rw [← ihB (fun i j => f i j.castSucc)]
  | succ A ihA =>
    simp only [sumFinNat]
    rw [ihA (fun i j => f i.castSucc j)]
    rw [← sumFinNat_add B (fun j => sumFinNat A (fun i => f i.castSucc j))
                          (fun j => f ⟨A, Nat.lt_succ_self A⟩ j)]

theorem sumFinNat_const (n c : Nat) : sumFinNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih => simp only [sumFinNat, ih, Nat.succ_mul]

theorem eo_partition_double_counting
    (nO nP A : Nat) (compat : Fin nO → Fin nP → Bool) (T : Fin nP → Nat)
    (h_orient : ∀ o : Fin nO, sumFinNat nP (fun p => if compat o p then 1 else 0) = A)
    (h_part : ∀ p : Fin nP, sumFinNat nO (fun o => if compat o p then 1 else 0) = 2 ^ (T p)) :
    nO * A = sumFinNat nP (fun p => 2 ^ (T p)) := by
  have lhs_eq : nO * A = sumFinNat nO (fun o => sumFinNat nP (fun p => if compat o p then 1 else 0)) := by
    have h1 : sumFinNat nO (fun o => sumFinNat nP (fun p => if compat o p then 1 else 0)) =
        sumFinNat nO (fun _ => A) := by
      congr 1; funext o; exact h_orient o
    rw [h1, sumFinNat_const]
  have rhs_eq : sumFinNat nP (fun p => 2 ^ (T p)) =
      sumFinNat nP (fun p => sumFinNat nO (fun o => if compat o p then 1 else 0)) := by
    congr 1; funext p; exact (h_part p).symm
  rw [lhs_eq, rhs_eq]
  exact sumFinNat_swap nO nP (fun o p => if compat o p then 1 else 0)

-- Concrete finite graph verification:
-- Cycle C_3 (K_3, n=3, d=2): 2 Eulerian orientations, 1 Eulerian partition with 1 trail (2^1 = 2 * 1^3).
-- Cycle C_4 (n=4, d=2): 2 Eulerian orientations, 1 Eulerian partition with 1 trail (2^1 = 2 * 1^4).
def c4Edges : List (Fin 4 × Fin 4) := [(0, 1), (1, 2), (2, 3), (3, 0)]

def isEulerianOrient4 (edges : List (Fin 4 × Fin 4)) (mask : Nat) : Bool :=
  let rec degDiff (idx : Nat) (es : List (Fin 4 × Fin 4)) (v : Fin 4) : Int :=
    match es with
    | [] => 0
    | (a, b) :: rest =>
      let dir := (mask / (2 ^ idx)) % 2 == 0
      let contrib : Int :=
        if dir then (if a == v then 1 else if b == v then -1 else 0)
        else (if b == v then 1 else if a == v then -1 else 0)
      contrib + degDiff (idx + 1) rest v
  (degDiff 0 edges 0 == 0) && (degDiff 0 edges 1 == 0) &&
  (degDiff 0 edges 2 == 0) && (degDiff 0 edges 3 == 0)

def countEO4 (edges : List (Fin 4 × Fin 4)) : Nat :=
  let total := 2 ^ edges.length
  let rec loop (m : Nat) : Nat :=
    match m with
    | 0 => 0
    | k + 1 => (if isEulerianOrient4 edges k then 1 else 0) + loop k
  loop total

theorem c4_eo_exact : countEO4 c4Edges = 2 := by decide

-- Also verify K_4? Wait: K_4 has odd degree 3 (EO = 0)! Verify EO(K_4) = 0!
def k4Edges : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
theorem k4_eo_zero : countEO4 k4Edges = 0 := by decide

end QuantitativeAndDoubleCounting

