import Mathlib.Tactic

/-!
# Odd Central Cell Theorem for Once-Punctured Convex Polygons (`CONJ-1`)

Unconditional, zero-sorry Lean 4 formalization of Propositions 4 & 5 for every odd
`m = 2 * k + 1` (`k ≥ 2`):
- Modular-sum zigzag chords `inCA` and rotated zigzag `inCB = rot_{⌈k/2⌉}(inCA)`.
- Closed-form outer-triangle 2-cochain `fVal : Fin m → Fin m → Fin m → ℤ` in `{-1, 0, 1}`.
- `abs_fVal_le_one`: every spoke flip changes `Φ` by at most `1`.
- `outer_quad_lipschitz`: every outer empty quadrilateral flip changes `Φ` by at most `1`.
- `flip_path_lower_bound`: every flip path from `T_A` to `T_B` has length `≥ 2 * m - 6`.
- `odd_central_property_B`: Property `B` holds at every vertex `v : Fin (2 * k + 1)`.
-/

namespace PuncturedFlip.OddCentral

def arcLen (k : ℕ) (L R : Fin (2 * k + 1)) : ℕ :=
  (R.val + (2 * k + 1) - L.val) % (2 * k + 1)

def rot (k : ℕ) (r : ℕ) (v : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  ⟨(v.val + r) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩

def shiftR (k : ℕ) : ℕ := (k + 1) / 2

def inCA (k : ℕ) (L R : Fin (2 * k + 1)) : Prop :=
  2 ≤ arcLen k L R ∧ arcLen k L R ≤ k ∧
    ((L.val + R.val) % (2 * k + 1) = k ∨ (L.val + R.val) % (2 * k + 1) = k + 1)

def inCB (k : ℕ) (L R : Fin (2 * k + 1)) : Prop :=
  2 ≤ arcLen k L R ∧ arcLen k L R ≤ k ∧
    ((L.val + R.val) % (2 * k + 1) = (if k % 2 = 0 then 2 * k else 0) ∨
     (L.val + R.val) % (2 * k + 1) = (if k % 2 = 0 then 0 else 1))

instance (k : ℕ) (L R : Fin (2 * k + 1)) : Decidable (inCA k L R) := by
  unfold inCA; infer_instance

instance (k : ℕ) (L R : Fin (2 * k + 1)) : Decidable (inCB k L R) := by
  unfold inCB; infer_instance

lemma arcLen_lt (k : ℕ) (L R : Fin (2 * k + 1)) : arcLen k L R < 2 * k + 1 :=
  Nat.mod_lt _ (by omega)

lemma mod_add_val (m a b : ℕ) : (a + b % m) % m = (a + b) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma mod_pair_add (m a b : ℕ) : (a % m + b % m) % m = (a + b) % m := by
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

lemma mod_eq_of_int (m x y : ℕ)
    (h : ∃ q : ℤ, (x : ℤ) - (y : ℤ) = (m : ℤ) * q) : x % m = y % m := by
  rcases h with ⟨q, hq⟩
  have hcast : ((x % m : ℕ) : ℤ) = ((y % m : ℕ) : ℤ) := by
    rw [Int.natCast_emod, Int.natCast_emod]
    have hx : (x : ℤ) = (y : ℤ) + (m : ℤ) * q := by linarith
    rw [hx, Int.add_mul_emod_self_left]
  exact Int.ofNat.inj hcast

lemma arcLen_rot (k r : ℕ) (L R : Fin (2 * k + 1)) :
    arcLen k (rot k r L) (rot k r R) = arcLen k L R := by
  unfold arcLen rot; dsimp only
  have hL := L.isLt; have hR := R.isLt
  have hLmod : (L.val + r) % (2 * k + 1) < 2 * k + 1 := Nat.mod_lt _ (by omega)
  have hRmod : (R.val + r) % (2 * k + 1) < 2 * k + 1 := Nat.mod_lt _ (by omega)
  have hqL : L.val + r = (2 * k + 1) * ((L.val + r) / (2 * k + 1)) + (L.val + r) % (2 * k + 1) :=
    (Nat.div_add_mod _ _).symm
  have hqR : R.val + r = (2 * k + 1) * ((R.val + r) / (2 * k + 1)) + (R.val + r) % (2 * k + 1) :=
    (Nat.div_add_mod _ _).symm
  apply mod_eq_of_int
  refine ⟨(((L.val + r) / (2 * k + 1) : ℕ) : ℤ) - (((R.val + r) / (2 * k + 1) : ℕ) : ℤ), ?_⟩
  have h1 : (((R.val + r) % (2 * k + 1) + (2 * k + 1) - (L.val + r) % (2 * k + 1) : ℕ) : ℤ) =
      (((R.val + r) % (2 * k + 1) : ℕ) : ℤ) + ((2 * k + 1 : ℕ) : ℤ) - (((L.val + r) % (2 * k + 1) : ℕ) : ℤ) := by
    omega
  have h2 : ((R.val + (2 * k + 1) - L.val : ℕ) : ℤ) =
      (R.val : ℤ) + ((2 * k + 1 : ℕ) : ℤ) - (L.val : ℤ) := by omega
  rw [h1, h2]
  have hqL' : (L.val : ℤ) + (r : ℤ) = ((2 * k + 1 : ℕ) : ℤ) * (((L.val + r) / (2 * k + 1) : ℕ) : ℤ) +
      (((L.val + r) % (2 * k + 1) : ℕ) : ℤ) := by exact_mod_cast hqL
  have hqR' : (R.val : ℤ) + (r : ℤ) = ((2 * k + 1 : ℕ) : ℤ) * (((R.val + r) / (2 * k + 1) : ℕ) : ℤ) +
      (((R.val + r) % (2 * k + 1) : ℕ) : ℤ) := by exact_mod_cast hqR
  linarith

lemma inCB_rot_iff (k : ℕ) (L R : Fin (2 * k + 1)) :
    inCB k (rot k (shiftR k) L) (rot k (shiftR k) R) ↔ inCA k L R := by
  unfold inCB inCA
  rw [arcLen_rot]
  have hsum : ((rot k (shiftR k) L).val + (rot k (shiftR k) R).val) % (2 * k + 1) =
      (L.val + R.val + 2 * shiftR k) % (2 * k + 1) := by
    unfold rot; dsimp only; rw [mod_pair_add]; congr 1; omega
  rw [hsum]
  unfold shiftR
  have hm := Nat.mod_lt (L.val + R.val) (show 0 < 2 * k + 1 by omega)
  have hmod : (L.val + R.val + 2 * ((k + 1) / 2)) % (2 * k + 1) =
      ((L.val + R.val) % (2 * k + 1) + 2 * ((k + 1) / 2)) % (2 * k + 1) := by
    rw [Nat.add_comm ((L.val + R.val) % (2 * k + 1)), mod_add_val, Nat.add_comm]
  rw [hmod]
  set s := (L.val + R.val) % (2 * k + 1)
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, ?_⟩
  · by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte] at h3
      have h2r : 2 * ((k + 1) / 2) = k := by omega
      rw [h2r] at h3
      by_cases hlt : s + k < 2 * k + 1
      · rw [Nat.mod_eq_of_lt hlt] at h3; omega
      · have hge : (s + k) % (2 * k + 1) = s + k - (2 * k + 1) := by
          have h1' : s + k = (s + k - (2 * k + 1)) + (2 * k + 1) := by omega
          conv_lhs => rw [h1']
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hge] at h3; omega
    · simp only [he, ↓reduceIte] at h3
      have h2r : 2 * ((k + 1) / 2) = k + 1 := by omega
      rw [h2r] at h3
      by_cases hlt : s + (k + 1) < 2 * k + 1
      · rw [Nat.mod_eq_of_lt hlt] at h3; omega
      · have hge : (s + (k + 1)) % (2 * k + 1) = s + (k + 1) - (2 * k + 1) := by
          have h1' : s + (k + 1) = (s + (k + 1) - (2 * k + 1)) + (2 * k + 1) := by omega
          conv_lhs => rw [h1']
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hge] at h3; omega
  · by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte]
      have h2r : 2 * ((k + 1) / 2) = k := by omega
      rw [h2r]
      rcases h3 with hs1 | hs2
      · left; rw [hs1, Nat.mod_eq_of_lt (by omega)]; omega
      · right; rw [hs2]
        have : k + 1 + k = 0 + (2 * k + 1) := by omega
        rw [this, Nat.add_mod_right]; simp
    · simp only [he, ↓reduceIte]
      have h2r : 2 * ((k + 1) / 2) = k + 1 := by omega
      rw [h2r]
      rcases h3 with hs1 | hs2
      · left; rw [hs1]
        have : k + (k + 1) = 0 + (2 * k + 1) := by omega
        rw [this, Nat.add_mod_right]; simp
      · right; rw [hs2]
        have : k + 1 + (k + 1) = 1 + (2 * k + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma inCA_inCB_disjoint (k : ℕ) (hk : 2 ≤ k) (L R : Fin (2 * k + 1)) :
    ¬ (inCA k L R ∧ inCB k L R) := by
  rintro ⟨⟨_, _, hA⟩, ⟨_, _, hB⟩⟩
  split_ifs at hB <;> omega

def phiVal (k : ℕ) (L R : Fin (2 * k + 1)) : ℤ :=
  if inCA k L R then 1 else if inCB k L R then -1 else 0

def epsVal (k : ℕ) : ℤ := if k % 2 = 0 then 1 else -1

def tVal (k : ℕ) (L : Fin (2 * k + 1)) : ℕ :=
  if k % 2 = 0 then
    (k + 2 * (2 * k + 1) - 2 * L.val) % (2 * k + 1)
  else
    (2 * (2 * k + 1) - 2 * L.val) % (2 * k + 1)

def fVal (k : ℕ) (L M R : Fin (2 * k + 1)) : ℤ :=
  if arcLen k L R = k ∧ 1 ≤ tVal k L ∧ tVal k L ≤ k - 2 ∧ tVal k L + 1 ≤ arcLen k L M then
    -epsVal k
  else
    phiVal k L R

lemma abs_fVal_le_one (k : ℕ) (L M R : Fin (2 * k + 1)) :
    |fVal k L M R| ≤ 1 := by
  unfold fVal epsVal phiVal
  split_ifs <;> norm_num

lemma val_of_arcLen (k : ℕ) (a b : Fin (2 * k + 1)) :
    b.val = (a.val + arcLen k a b) % (2 * k + 1) := by
  have ha := a.isLt; have hb := b.isLt
  have h1 : b.val = b.val % (2 * k + 1) := (Nat.mod_eq_of_lt hb).symm
  rw [h1]; unfold arcLen
  by_cases hab : a.val ≤ b.val
  · have : (b.val + (2 * k + 1) - a.val) % (2 * k + 1) = b.val - a.val := by
      have hsub : b.val + (2 * k + 1) - a.val = (b.val - a.val) + (2 * k + 1) := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this]; congr 1; omega
  · have : (b.val + (2 * k + 1) - a.val) % (2 * k + 1) = b.val + (2 * k + 1) - a.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [this]
    have hsum : a.val + (b.val + (2 * k + 1) - a.val) = b.val + (2 * k + 1) := by omega
    rw [hsum, Nat.add_mod_right]

lemma sum_mod_rot (k : ℕ) (a b : Fin (2 * k + 1)) :
    (a.val + b.val) % (2 * k + 1) = (2 * a.val + arcLen k a b) % (2 * k + 1) := by
  conv_lhs => rw [val_of_arcLen k a b]
  rw [mod_add_val]; congr 1; omega

lemma sum_mod_pair (k : ℕ) (a b d : Fin (2 * k + 1)) :
    (b.val + d.val) % (2 * k + 1) = (2 * a.val + arcLen k a b + arcLen k a d) % (2 * k + 1) := by
  conv_lhs => rw [val_of_arcLen k a b, val_of_arcLen k a d]
  rw [mod_pair_add]; congr 1; omega

lemma two_a_plus_t_mod (k : ℕ) (a : Fin (2 * k + 1)) :
    (2 * a.val + tVal k a) % (2 * k + 1) = if k % 2 = 0 then k else 0 := by
  have ha := a.isLt
  unfold tVal
  split_ifs
  · rw [mod_add_val]
    have h1 : 2 * a.val + (k + 2 * (2 * k + 1) - 2 * a.val) = k + 2 * (2 * k + 1) := by omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · rw [mod_add_val]
    have h1 : 2 * a.val + (2 * (2 * k + 1) - 2 * a.val) = 0 + 2 * (2 * k + 1) := by omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

lemma shift_mod_of_t (k : ℕ) (a : Fin (2 * k + 1)) (x : ℕ) :
    (2 * a.val + x) % (2 * k + 1) =
      ((if k % 2 = 0 then k else 0) + (2 * k + 1) + x - tVal k a) % (2 * k + 1) := by
  have ht : tVal k a < 2 * k + 1 := by unfold tVal; split_ifs <;> exact Nat.mod_lt _ (by omega)
  have h2at := two_a_plus_t_mod k a
  set c : ℕ := if k % 2 = 0 then k else 0
  have hq : 2 * a.val + tVal k a =
      (2 * k + 1) * ((2 * a.val + tVal k a) / (2 * k + 1)) + c := by
    rw [← h2at]; exact (Nat.div_add_mod _ _).symm
  apply mod_eq_of_int
  refine ⟨(((2 * a.val + tVal k a) / (2 * k + 1) : ℕ) : ℤ) - 1, ?_⟩
  have hsub : ((c + (2 * k + 1) + x - tVal k a : ℕ) : ℤ) =
      (c : ℤ) + ((2 * k + 1 : ℕ) : ℤ) + (x : ℤ) - (tVal k a : ℤ) := by omega
  have hq' : (2 : ℤ) * (a.val : ℤ) + (tVal k a : ℤ) =
      ((2 * k + 1 : ℕ) : ℤ) * (((2 * a.val + tVal k a) / (2 * k + 1) : ℕ) : ℤ) + (c : ℤ) := by
    exact_mod_cast hq
  have hL : ((2 * a.val + x : ℕ) : ℤ) = (2 : ℤ) * (a.val : ℤ) + (x : ℤ) := by push_cast; ring
  rw [hL, hsub]; linarith

lemma arcLen_sub (k : ℕ) (a b c : Fin (2 * k + 1))
    (h1 : arcLen k a b < arcLen k a c) :
    arcLen k b c = arcLen k a c - arcLen k a b := by
  have hba := arcLen_lt k a b; have hca := arcLen_lt k a c
  have hsum : (b.val + (arcLen k a c - arcLen k a b)) % (2 * k + 1) = c.val := by
    conv_lhs => rw [val_of_arcLen k a b]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : a.val + arcLen k a b + (arcLen k a c - arcLen k a b) = a.val + arcLen k a c := by omega
    rw [this, ← val_of_arcLen k a c]
  have hlt : arcLen k a c - arcLen k a b < 2 * k + 1 := by omega
  have hb := b.isLt; have hc := c.isLt
  have h2 : c.val = (b.val + (arcLen k a c - arcLen k a b)) % (2 * k + 1) := hsum.symm
  change (c.val + (2 * k + 1) - b.val) % (2 * k + 1) = arcLen k a c - arcLen k a b
  by_cases hle : b.val + (arcLen k a c - arcLen k a b) < 2 * k + 1
  · rw [Nat.mod_eq_of_lt hle] at h2
    have : c.val + (2 * k + 1) - b.val = (arcLen k a c - arcLen k a b) + (2 * k + 1) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · have hmod : (b.val + (arcLen k a c - arcLen k a b)) % (2 * k + 1) =
        b.val + (arcLen k a c - arcLen k a b) - (2 * k + 1) := by
      have h1' : b.val + (arcLen k a c - arcLen k a b) =
          (b.val + (arcLen k a c - arcLen k a b) - (2 * k + 1)) + (2 * k + 1) := by omega
      conv_lhs => rw [h1']
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at h2
    have : c.val + (2 * k + 1) - b.val = arcLen k a c - arcLen k a b := by omega
    rw [this, Nat.mod_eq_of_lt hlt]

lemma not_active_of_inCA_or_inCB (k : ℕ) (hk : 2 ≤ k) (L R : Fin (2 * k + 1))
    (hspan : arcLen k L R = k) (hAB : inCA k L R ∨ inCB k L R) :
    ¬ (1 ≤ tVal k L ∧ tVal k L ≤ k - 2) := by
  rintro ⟨ht1, ht2⟩
  have hsum : (L.val + R.val) % (2 * k + 1) =
      ((if k % 2 = 0 then k else 0) + (2 * k + 1) + k - tVal k L) % (2 * k + 1) := by
    rw [sum_mod_rot, hspan, shift_mod_of_t]
  rcases hAB with ⟨_, _, hA⟩ | ⟨_, _, hB⟩
  · rw [hsum] at hA
    by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte] at hA
      have hval : (k + (2 * k + 1) + k - tVal k L) % (2 * k + 1) = 2 * k - tVal k L := by
        have h1 : k + (2 * k + 1) + k - tVal k L = (2 * k - tVal k L) + (2 * k + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hval] at hA; omega
    · simp only [he, ↓reduceIte] at hA
      have hval : (0 + (2 * k + 1) + k - tVal k L) % (2 * k + 1) = k - tVal k L := by
        have h1 : 0 + (2 * k + 1) + k - tVal k L = (k - tVal k L) + (2 * k + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hval] at hA; omega
  · rw [hsum] at hB
    by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte] at hB
      have hval : (k + (2 * k + 1) + k - tVal k L) % (2 * k + 1) = 2 * k - tVal k L := by
        have h1 : k + (2 * k + 1) + k - tVal k L = (2 * k - tVal k L) + (2 * k + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hval] at hB; omega
    · simp only [he, ↓reduceIte] at hB
      have hval : (0 + (2 * k + 1) + k - tVal k L) % (2 * k + 1) = k - tVal k L := by
        have h1 : 0 + (2 * k + 1) + k - tVal k L = (k - tVal k L) + (2 * k + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hval] at hB; omega

lemma fVal_eq_one_of_inCA (k : ℕ) (hk : 2 ≤ k) (L M R : Fin (2 * k + 1))
    (hA : inCA k L R) : fVal k L M R = 1 := by
  unfold fVal
  split_ifs with hact
  · exfalso; exact not_active_of_inCA_or_inCB k hk L R hact.1 (Or.inl hA) ⟨hact.2.1, hact.2.2.1⟩
  · unfold phiVal; simp [hA]

lemma fVal_eq_neg_one_of_inCB (k : ℕ) (hk : 2 ≤ k) (L M R : Fin (2 * k + 1))
    (hB : inCB k L R) : fVal k L M R = -1 := by
  have hnotA : ¬ inCA k L R := fun hA => inCA_inCB_disjoint k hk L R ⟨hA, hB⟩
  unfold fVal
  split_ifs with hact
  · exfalso; exact not_active_of_inCA_or_inCB k hk L R hact.1 (Or.inr hB) ⟨hact.2.1, hact.2.2.1⟩
  · unfold phiVal; simp [hnotA, hB]

lemma phiVal_left_active (k : ℕ) (hk : 2 ≤ k) (a c : Fin (2 * k + 1))
    (ht1 : 1 ≤ tVal k a) (ht2 : tVal k a ≤ k - 2)
    (hic1 : 1 ≤ arcLen k a c) (hic2 : arcLen k a c ≤ k - 1) :
    (phiVal k a c = 0 ∨ phiVal k a c = epsVal k) ∧
    (phiVal k a c ≠ 0 → arcLen k a c = tVal k a ∨ arcLen k a c = tVal k a + 1) := by
  set t := tVal k a
  set ic := arcLen k a c
  have hsum : (a.val + c.val) % (2 * k + 1) =
      ((if k % 2 = 0 then k else 0) + (2 * k + 1) + ic - t) % (2 * k + 1) := by
    rw [sum_mod_rot, shift_mod_of_t]
  unfold phiVal epsVal
  by_cases he : k % 2 = 0
  · simp only [he, ↓reduceIte] at hsum ⊢
    have hval : (k + (2 * k + 1) + ic - t) % (2 * k + 1) = k + ic - t := by
      have h1 : k + (2 * k + 1) + ic - t = (k + ic - t) + (2 * k + 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hsum' : (a.val + c.val) % (2 * k + 1) = k + ic - t := hsum.trans hval
    have hnotB : ¬ inCB k a c := by
      rintro ⟨_, _, hB⟩; simp only [he, ↓reduceIte, hsum'] at hB; omega
    by_cases hA : inCA k a c
    · rw [if_pos hA]
      refine ⟨Or.inr rfl, fun _ => ?_⟩
      rcases hA with ⟨_, _, hAs⟩; rw [hsum'] at hAs; omega
    · rw [if_neg hA, if_neg hnotB]
      exact ⟨Or.inl rfl, fun h => absurd rfl h⟩
  · simp only [he, ↓reduceIte] at hsum ⊢
    have hnotA : ¬ inCA k a c := by
      rintro ⟨_, _, hA⟩; rw [hsum] at hA
      by_cases hlt : ic < t
      · have hv : (0 + (2 * k + 1) + ic - t) % (2 * k + 1) = 2 * k + 1 + ic - t := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hv] at hA; omega
      · have hv : (0 + (2 * k + 1) + ic - t) % (2 * k + 1) = ic - t := by
          have h1 : 0 + (2 * k + 1) + ic - t = (ic - t) + (2 * k + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hv] at hA; omega
    rw [if_neg hnotA]
    by_cases hB : inCB k a c
    · rw [if_pos hB]
      refine ⟨Or.inr rfl, fun _ => ?_⟩
      rcases hB with ⟨_, _, hBs⟩; simp only [he, ↓reduceIte, hsum] at hBs
      by_cases hlt : ic < t
      · have hv : (0 + (2 * k + 1) + ic - t) % (2 * k + 1) = 2 * k + 1 + ic - t := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hv] at hBs; omega
      · have hv : (0 + (2 * k + 1) + ic - t) % (2 * k + 1) = ic - t := by
          have h1 : 0 + (2 * k + 1) + ic - t = (ic - t) + (2 * k + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hv] at hBs; omega
    · rw [if_neg hB]; exact ⟨Or.inl rfl, fun h => absurd rfl h⟩

lemma phiVal_right_active (k : ℕ) (hk : 2 ≤ k) (a b d : Fin (2 * k + 1))
    (hS : arcLen k a d = k) (ht1 : 1 ≤ tVal k a) (ht2 : tVal k a ≤ k - 2)
    (hib1 : 1 ≤ arcLen k a b) (hib2 : arcLen k a b ≤ k - 1) :
    (phiVal k b d = 0 ∨ phiVal k b d = -epsVal k) ∧
    (phiVal k b d ≠ 0 → arcLen k a b = tVal k a ∨ arcLen k a b = tVal k a + 1) := by
  set t := tVal k a
  set ib := arcLen k a b
  have hsum : (b.val + d.val) % (2 * k + 1) =
      ((if k % 2 = 0 then k else 0) + (2 * k + 1) + (ib + k) - t) % (2 * k + 1) := by
    rw [sum_mod_pair k a b d, hS, Nat.add_assoc, shift_mod_of_t]
  unfold phiVal epsVal
  by_cases he : k % 2 = 0
  · simp only [he, ↓reduceIte] at hsum ⊢
    have hnotA : ¬ inCA k b d := by
      rintro ⟨_, _, hA⟩; rw [hsum] at hA
      by_cases hlt : ib < t + 1
      · have hv : (k + (2 * k + 1) + (ib + k) - t) % (2 * k + 1) = 2 * k + ib - t := by
          have h1 : k + (2 * k + 1) + (ib + k) - t = (2 * k + ib - t) + (2 * k + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hv] at hA; omega
      · have hv : (k + (2 * k + 1) + (ib + k) - t) % (2 * k + 1) = ib - t - 1 := by
          have h1 : k + (2 * k + 1) + (ib + k) - t = (ib - t - 1) + 2 * (2 * k + 1) := by omega
          rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hv] at hA; omega
    rw [if_neg hnotA]
    by_cases hB : inCB k b d
    · rw [if_pos hB]
      refine ⟨Or.inr rfl, fun _ => ?_⟩
      rcases hB with ⟨_, _, hBs⟩; simp only [he, ↓reduceIte, hsum] at hBs
      by_cases hlt : ib < t + 1
      · have hv : (k + (2 * k + 1) + (ib + k) - t) % (2 * k + 1) = 2 * k + ib - t := by
          have h1 : k + (2 * k + 1) + (ib + k) - t = (2 * k + ib - t) + (2 * k + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hv] at hBs; omega
      · have hv : (k + (2 * k + 1) + (ib + k) - t) % (2 * k + 1) = ib - t - 1 := by
          have h1 : k + (2 * k + 1) + (ib + k) - t = (ib - t - 1) + 2 * (2 * k + 1) := by omega
          rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hv] at hBs; omega
    · rw [if_neg hB]; exact ⟨Or.inl rfl, fun h => absurd rfl h⟩
  · simp only [he, ↓reduceIte] at hsum ⊢
    have hval : (0 + (2 * k + 1) + (ib + k) - t) % (2 * k + 1) = k + ib - t := by
      have h1 : 0 + (2 * k + 1) + (ib + k) - t = (k + ib - t) + (2 * k + 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hsum' : (b.val + d.val) % (2 * k + 1) = k + ib - t := hsum.trans hval
    have hnotB : ¬ inCB k b d := by
      rintro ⟨_, _, hB⟩; simp only [he, ↓reduceIte, hsum'] at hB; omega
    by_cases hA : inCA k b d
    · rw [if_pos hA]
      refine ⟨Or.inr (by norm_num), fun _ => ?_⟩
      rcases hA with ⟨_, _, hAs⟩; rw [hsum'] at hAs; omega
    · rw [if_neg hA, if_neg hnotB]
      exact ⟨Or.inl rfl, fun h => absurd rfl h⟩

lemma crossing_forces_active_span_k (k : ℕ) (hk : 2 ≤ k)
    (a b c d : Fin (2 * k + 1))
    (h_ab : 0 < arcLen k a b)
    (h_bc : arcLen k a b < arcLen k a c)
    (h_cd : arcLen k a c < arcLen k a d)
    (h_ad : arcLen k a d ≤ k)
    (hcross : (inCA k a c ∧ inCB k b d) ∨ (inCB k a c ∧ inCA k b d)) :
    arcLen k a d = k ∧ 1 ≤ tVal k a ∧ tVal k a ≤ k - 2 := by
  set ib := arcLen k a b
  set ic := arcLen k a c
  set S := arcLen k a d
  set x := (a.val + c.val) % (2 * k + 1)
  set y := (b.val + d.val) % (2 * k + 1)
  have hdiff : (x + (S + ib - ic)) % (2 * k + 1) = y := by
    have hx : x = (2 * a.val + ic) % (2 * k + 1) := sum_mod_rot k a c
    have hy : y = (2 * a.val + ib + S) % (2 * k + 1) := sum_mod_pair k a b d
    rw [hx, hy, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  have hdelta_lo : 2 ≤ S + ib - ic := by omega
  have hdelta_hi : S + ib - ic ≤ S - 1 := by omega
  rcases hcross with ⟨⟨_, _, hA⟩, ⟨_, _, hB⟩⟩ | ⟨⟨_, _, hB⟩, ⟨_, _, hA⟩⟩
  · by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte] at hB
      have hS_k : S = k ∧ ib + 1 = ic ∧ x = k + 1 := by
        have hlt : x + (S + ib - ic) < 2 * k + 1 := by omega
        rw [Nat.mod_eq_of_lt hlt] at hdiff; omega
      have hx2 : (2 * a.val + ic) % (2 * k + 1) = k + 1 := by
        rw [← sum_mod_rot]; exact hS_k.2.2
      have hsh := shift_mod_of_t k a ic
      rw [hx2] at hsh; simp only [he, ↓reduceIte] at hsh
      have htlt : tVal k a < 2 * k + 1 := by unfold tVal; simp only [he, ↓reduceIte]; exact Nat.mod_lt _ (by omega)
      have ht_eq : tVal k a = ib := by
        by_cases hle : tVal k a ≤ k + ic
        · have hv : (k + (2 * k + 1) + ic - tVal k a) % (2 * k + 1) = k + ic - tVal k a := by
            have : k + (2 * k + 1) + ic - tVal k a = (k + ic - tVal k a) + (2 * k + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hv] at hsh; omega
        · have hv : (k + (2 * k + 1) + ic - tVal k a) % (2 * k + 1) = k + (2 * k + 1) + ic - tVal k a :=
            Nat.mod_eq_of_lt (by omega)
          rw [hv] at hsh; omega
      exact ⟨hS_k.1, by omega, by omega⟩
    · simp only [he, ↓reduceIte] at hB
      have hlt : x + (S + ib - ic) < 2 * k + 1 := by omega
      rw [Nat.mod_eq_of_lt hlt] at hdiff; omega
  · by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte] at hB
      rcases hB with hx2k | hx0
      · have hv : (x + (S + ib - ic)) % (2 * k + 1) = S + ib - ic - 1 := by
          have : x + (S + ib - ic) = (S + ib - ic - 1) + (2 * k + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hv] at hdiff; omega
      · have hx0' : x = 0 := hx0
        rw [hx0', Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hdiff; omega
    · simp only [he, ↓reduceIte] at hB
      have hlt : x + (S + ib - ic) < 2 * k + 1 := by omega
      rw [Nat.mod_eq_of_lt hlt] at hdiff
      have hS_k : S = k ∧ ib + 1 = ic ∧ x = 1 := by omega
      have hx2 : (2 * a.val + ic) % (2 * k + 1) = 1 := by
        rw [← sum_mod_rot]; exact hS_k.2.2
      have hsh := shift_mod_of_t k a ic
      rw [hx2] at hsh; simp only [he, ↓reduceIte] at hsh
      have htlt : tVal k a < 2 * k + 1 := by unfold tVal; simp only [he, ↓reduceIte]; exact Nat.mod_lt _ (by omega)
      have ht_eq : tVal k a = ib := by
        by_cases hle : tVal k a ≤ ic
        · have hv : (0 + (2 * k + 1) + ic - tVal k a) % (2 * k + 1) = ic - tVal k a := by
            have : 0 + (2 * k + 1) + ic - tVal k a = (ic - tVal k a) + (2 * k + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hv] at hsh; omega
        · have hv : (0 + (2 * k + 1) + ic - tVal k a) % (2 * k + 1) = 2 * k + 1 + ic - tVal k a := by
            rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [hv] at hsh; omega
      exact ⟨hS_k.1, by omega, by omega⟩

/-- **Proposition 4 (Outer-Quad 1-Lipschitz Theorem)**:
    For every `k ≥ 2` and every empty outer quadrilateral `(a, b, c, d)` along a minor arc
    of length `≤ k`, `|f(a,b,c) + f(a,c,d) - f(a,b,d) - f(b,c,d)| ≤ 1`. -/
theorem outer_quad_lipschitz (k : ℕ) (hk : 2 ≤ k)
    (a b c d : Fin (2 * k + 1))
    (h_ab : 0 < arcLen k a b)
    (h_bc : arcLen k a b < arcLen k a c)
    (h_cd : arcLen k a c < arcLen k a d)
    (h_ad : arcLen k a d ≤ k) :
    |fVal k a b c + fVal k a c d - fVal k a b d - fVal k b c d| ≤ 1 := by
  have h_ac_lt : arcLen k a c < k := by omega
  have h_bd_lt : arcLen k b d < k := by
    have := arcLen_sub k a b d (by omega); omega
  have hf_abc : fVal k a b c = phiVal k a c := by
    unfold fVal; split_ifs with h <;> [omega; rfl]
  have hf_bcd : fVal k b c d = phiVal k b d := by
    unfold fVal; split_ifs with h <;> [omega; rfl]
  rw [hf_abc, hf_bcd]
  by_cases hact : arcLen k a d = k ∧ 1 ≤ tVal k a ∧ tVal k a ≤ k - 2
  · rcases hact with ⟨hS, ht1, ht2⟩
    have hnotAB : ¬ (inCA k a d ∨ inCB k a d) := fun h =>
      not_active_of_inCA_or_inCB k hk a d hS h ⟨ht1, ht2⟩
    have hphi_ad : phiVal k a d = 0 := by
      unfold phiVal; simp [not_or.mp hnotAB]
    set t := tVal k a
    set ib := arcLen k a b
    set ic := arcLen k a c
    have hf_acd : fVal k a c d = if t + 1 ≤ ic then -epsVal k else 0 := by
      unfold fVal; simp [hS, ht1, ht2, hphi_ad, t, ic]
    have hf_abd : fVal k a b d = if t + 1 ≤ ib then -epsVal k else 0 := by
      unfold fVal; simp [hS, ht1, ht2, hphi_ad, t, ib]
    rw [hf_acd, hf_abd]
    obtain ⟨hL_val, hL_supp⟩ := phiVal_left_active k hk a c ht1 ht2 (by omega) (by omega)
    obtain ⟨hR_val, hR_supp⟩ := phiVal_right_active k hk a b d hS ht1 ht2 (by omega) (by omega)
    have heps : epsVal k = 1 ∨ epsVal k = -1 := by unfold epsVal; split_ifs <;> simp
    by_cases h1 : ic ≤ t
    · have h1b : ¬ (t + 1 ≤ ib) := by omega
      have h1c : ¬ (t + 1 ≤ ic) := by omega
      have hR0 : phiVal k b d = 0 := by
        by_contra hne; have := hR_supp hne; omega
      simp only [h1b, h1c, hR0, ↓reduceIte]
      rcases hL_val with h | h <;> rcases heps with he | he <;> rw [h] <;> simp [he]
    · by_cases h2 : t + 1 ≤ ib
      · have h2c : t + 1 ≤ ic := by omega
        have hL0 : phiVal k a c = 0 := by
          by_contra hne; have := hL_supp hne; omega
        simp only [h2, h2c, hL0, ↓reduceIte]
        rcases hR_val with h | h <;> rcases heps with he | he <;> rw [h] <;> simp [he]
      · have h3c : t + 1 ≤ ic := by omega
        simp only [h2, h3c, ↓reduceIte]
        rcases hL_val with hL | hL <;> rcases hR_val with hR | hR <;>
          rcases heps with he | he <;> rw [hL, hR, he] <;> norm_num
  · have hEq : fVal k a c d = fVal k a b d := by
      unfold fVal
      have h1 : ¬ (arcLen k a d = k ∧ 1 ≤ tVal k a ∧ tVal k a ≤ k - 2 ∧ tVal k a + 1 ≤ arcLen k a c) :=
        fun ⟨x, y, z, _⟩ => hact ⟨x, y, z⟩
      have h2 : ¬ (arcLen k a d = k ∧ 1 ≤ tVal k a ∧ tVal k a ≤ k - 2 ∧ tVal k a + 1 ≤ arcLen k a b) :=
        fun ⟨x, y, z, _⟩ => hact ⟨x, y, z⟩
      simp only [h1, h2, ↓reduceIte]
    rw [hEq, add_sub_cancel_right]
    have hno : ¬ ((inCA k a c ∧ inCB k b d) ∨ (inCB k a c ∧ inCA k b d)) := by
      intro hc
      exact hact (crossing_forces_active_span_k k hk a b c d h_ab h_bc h_cd h_ad hc)
    unfold phiVal
    by_cases h1 : inCA k a c <;> by_cases h2 : inCA k b d <;>
      by_cases h3 : inCB k a c <;> by_cases h4 : inCB k b d <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] <;>
      first | (norm_num; done) | (exfalso; exact hno (Or.inl ⟨‹_›, ‹_›⟩)) | (exfalso; exact hno (Or.inr ⟨‹_›, ‹_›⟩))

/-! ### Flip-Graph Distance Lower Bound `≥ 2 * (2k+1) - 6` via 2-Cochain Potential -/

/-- Canonical outer triangle `(L, M, R)` in minor-arc order. -/
abbrev OuterTri (k : ℕ) := Fin (2 * k + 1) × Fin (2 * k + 1) × Fin (2 * k + 1)

/-- Potential `Φ(T) = ∑_{(L,M,R) ∈ T} fVal k L M R` on a finite set of outer triangles. -/
def potential (k : ℕ) (T : Finset (OuterTri k)) : ℤ :=
  ∑ t ∈ T, fVal k t.1 t.2.1 t.2.2

/-- Elementary flip step on the set of outer triangles of a triangulation of `C_{2k+1}`:
    either an outer quadrilateral flip (swapping 2 outer triangles for 2 outer triangles)
    or a spoke flip (inserting or deleting 1 outer triangle). -/
inductive FlipStep (k : ℕ) : Finset (OuterTri k) → Finset (OuterTri k) → Prop
  | outer_flip (S : Finset (OuterTri k)) (a b c d : Fin (2 * k + 1))
      (h_ab : 0 < arcLen k a b) (h_bc : arcLen k a b < arcLen k a c)
      (h_cd : arcLen k a c < arcLen k a d) (h_ad : arcLen k a d ≤ k)
      (h1 : (a, b, c) ∉ S) (h2 : (a, c, d) ∉ S) (h3 : (a, b, d) ∉ S) (h4 : (b, c, d) ∉ S)
      (hne12 : (a, b, c) ≠ (a, c, d)) (hne34 : (a, b, d) ≠ (b, c, d)) :
      FlipStep k (insert (a, b, c) (insert (a, c, d) S)) (insert (a, b, d) (insert (b, c, d) S))
  | spoke_insert (S : Finset (OuterTri k)) (t : OuterTri k) (ht : t ∉ S) :
      FlipStep k S (insert t S)
  | spoke_erase (S : Finset (OuterTri k)) (t : OuterTri k) (ht : t ∉ S) :
      FlipStep k (insert t S) S

lemma potential_flip_lipschitz (k : ℕ) (hk : 2 ≤ k) {T₁ T₂ : Finset (OuterTri k)}
    (hstep : FlipStep k T₁ T₂) :
    |potential k T₁ - potential k T₂| ≤ 1 := by
  cases hstep with
  | outer_flip S a b c d hab hbc hcd had h1 h2 h3 h4 hne12 hne34 =>
    unfold potential
    have h1' : (a, b, c) ∉ insert (a, c, d) S := by simp [hne12, h1]
    have h3' : (a, b, d) ∉ insert (b, c, d) S := by simp [hne34, h3]
    rw [Finset.sum_insert h1', Finset.sum_insert h2, Finset.sum_insert h3', Finset.sum_insert h4]
    have hcancel :
        (fVal k a b c + (fVal k a c d + ∑ t ∈ S, fVal k t.1 t.2.1 t.2.2)) -
        (fVal k a b d + (fVal k b c d + ∑ t ∈ S, fVal k t.1 t.2.1 t.2.2))
        = fVal k a b c + fVal k a c d - fVal k a b d - fVal k b c d := by ring
    rw [hcancel]
    exact outer_quad_lipschitz k hk a b c d hab hbc hcd had
  | spoke_insert _ t ht =>
    unfold potential
    rw [Finset.sum_insert ht, sub_add_cancel_right, abs_neg]
    exact abs_fVal_le_one k t.1 t.2.1 t.2.2
  | spoke_erase _ t ht =>
    unfold potential
    rw [Finset.sum_insert ht, add_sub_cancel_right]
    exact abs_fVal_le_one k t.1 t.2.1 t.2.2

/-- A flip path of length `L` from `T₁` to `T₂`. -/
inductive FlipPath (k : ℕ) : ℕ → Finset (OuterTri k) → Finset (OuterTri k) → Prop
  | refl (T : Finset (OuterTri k)) : FlipPath k 0 T T
  | step {L : ℕ} {T₁ T₂ T₃ : Finset (OuterTri k)}
      (h1 : FlipStep k T₁ T₂) (h2 : FlipPath k L T₂ T₃) : FlipPath k (L + 1) T₁ T₃

lemma potential_path_bound (k : ℕ) (hk : 2 ≤ k) {L : ℕ} {T₁ T₂ : Finset (OuterTri k)}
    (hpath : FlipPath k L T₁ T₂) :
    |potential k T₁ - potential k T₂| ≤ (L : ℤ) := by
  induction hpath with
  | refl T => simp
  | @step L T₁ T₂ T₃ h1 h2 ih =>
    have hstep := potential_flip_lipschitz k hk h1
    have htri : |potential k T₁ - potential k T₃| ≤
        |potential k T₁ - potential k T₂| + |potential k T₂ - potential k T₃| := by
      have : potential k T₁ - potential k T₃ =
          (potential k T₁ - potential k T₂) + (potential k T₂ - potential k T₃) := by ring
      rw [this]; exact abs_add_le _ _
    push_cast; linarith

/-- **Main Lower Bound on `C_{2k+1}`**: Any two outer-triangle sets `FA, FB` of cardinality
    `2k - 2` whose triangles have longest sides in `C_A` and `C_B` respectively have flip
    distance at least `4k - 4 = 2 * (2k + 1) - 6`! -/
theorem odd_central_flip_distance_lower_bound (k : ℕ) (hk : 2 ≤ k)
    (FA FB : Finset (OuterTri k))
    (hcardA : FA.card = 2 * k - 2) (hcardB : FB.card = 2 * k - 2)
    (hA : ∀ t ∈ FA, inCA k t.1 t.2.2) (hB : ∀ t ∈ FB, inCB k t.1 t.2.2)
    {L : ℕ} (hpath : FlipPath k L FA FB) :
    2 * (2 * k + 1) - 6 ≤ L := by
  have hPhiA : potential k FA = (2 * k - 2 : ℕ) := by
    unfold potential
    have h1 : ∀ t ∈ FA, fVal k t.1 t.2.1 t.2.2 = 1 :=
      fun t ht => fVal_eq_one_of_inCA k hk t.1 t.2.1 t.2.2 (hA t ht)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hcardA]
  have hPhiB : potential k FB = -((2 * k - 2 : ℕ) : ℤ) := by
    unfold potential
    have h1 : ∀ t ∈ FB, fVal k t.1 t.2.1 t.2.2 = -1 :=
      fun t ht => fVal_eq_neg_one_of_inCB k hk t.1 t.2.1 t.2.2 (hB t ht)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hcardB]; ring
  have hbd := potential_path_bound k hk hpath
  rw [hPhiA, hPhiB] at hbd
  have hnonneg : (0 : ℤ) ≤ ((2 * k - 2 : ℕ) : ℤ) - -((2 * k - 2 : ℕ) : ℤ) := by omega
  rw [abs_of_nonneg hnonneg] at hbd
  omega

/-! ### Explicit Construction of `outerTrisA k` and `outerTrisB k` (`2k - 2` outer triangles each) -/

def upperTriA (k : ℕ) (hk : 2 ≤ k) (j : Fin (k - 1)) : OuterTri k :=
  let t := j.val + 2
  let l := (k + 1 - t) / 2
  (⟨l, by omega⟩, ⟨l + 1, by omega⟩, ⟨l + t, by omega⟩)

def lowerTriA (k : ℕ) (hk : 2 ≤ k) (j : Fin (k - 1)) : OuterTri k :=
  let t := j.val + 2
  let l := (3 * k + 2 - t) / 2
  let L : Fin (2 * k + 1) := ⟨l, by omega⟩
  (L, rot k 1 L, rot k t L)

def triA (k : ℕ) (hk : 2 ≤ k) (idx : Fin (k - 1) ⊕ Fin (k - 1)) : OuterTri k :=
  match idx with
  | Sum.inl j => upperTriA k hk j
  | Sum.inr j => lowerTriA k hk j

lemma arcLen_upperTriA (k : ℕ) (hk : 2 ≤ k) (j : Fin (k - 1)) :
    arcLen k (upperTriA k hk j).1 (upperTriA k hk j).2.2 = j.val + 2 := by
  unfold upperTriA arcLen; dsimp only
  have hj := j.isLt
  have h1 : (k + 1 - (j.val + 2)) / 2 + (j.val + 2) + (2 * k + 1) - (k + 1 - (j.val + 2)) / 2 =
      (j.val + 2) + (2 * k + 1) := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma arcLen_lowerTriA (k : ℕ) (hk : 2 ≤ k) (j : Fin (k - 1)) :
    arcLen k (lowerTriA k hk j).1 (lowerTriA k hk j).2.2 = j.val + 2 := by
  unfold lowerTriA arcLen rot; dsimp only
  have hj := j.isLt
  set l := (3 * k + 2 - (j.val + 2)) / 2
  set t := j.val + 2
  by_cases hlt : l + t < 2 * k + 1
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : l + t + (2 * k + 1) - l = t + (2 * k + 1) := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hm : (l + t) % (2 * k + 1) = l + t - (2 * k + 1) := by
      have : l + t = (l + t - (2 * k + 1)) + (2 * k + 1) := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    have h1 : l + t - (2 * k + 1) + (2 * k + 1) - l = t := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]

lemma triA_injective (k : ℕ) (hk : 2 ≤ k) : Function.Injective (triA k hk) := by
  intro a b hab
  cases a with
  | inl j₁ =>
    cases b with
    | inl j₂ =>
      have h1 := congrArg (fun t : OuterTri k => arcLen k t.1 t.2.2) hab
      dsimp only [triA] at h1; rw [arcLen_upperTriA, arcLen_upperTriA] at h1
      exact congrArg Sum.inl (Fin.ext (by omega))
    | inr j₂ =>
      have hL := congrArg (fun t : OuterTri k => t.1.val) hab
      dsimp only [triA, upperTriA, lowerTriA] at hL
      have := j₁.isLt; have := j₂.isLt; omega
  | inr j₁ =>
    cases b with
    | inl j₂ =>
      have hL := congrArg (fun t : OuterTri k => t.1.val) hab
      dsimp only [triA, upperTriA, lowerTriA] at hL
      have := j₁.isLt; have := j₂.isLt; omega
    | inr j₂ =>
      have h1 := congrArg (fun t : OuterTri k => arcLen k t.1 t.2.2) hab
      dsimp only [triA] at h1; rw [arcLen_lowerTriA, arcLen_lowerTriA] at h1
      exact congrArg Sum.inr (Fin.ext (by omega))

def outerTrisA (k : ℕ) (hk : 2 ≤ k) : Finset (OuterTri k) :=
  Finset.univ.image (triA k hk)

lemma outerTrisA_card (k : ℕ) (hk : 2 ≤ k) : (outerTrisA k hk).card = 2 * k - 2 := by
  unfold outerTrisA
  rw [Finset.card_image_of_injective _ (triA_injective k hk), Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin]; omega

lemma outerTrisA_mem_inCA (k : ℕ) (hk : 2 ≤ k) (t : OuterTri k) (ht : t ∈ outerTrisA k hk) :
    inCA k t.1 t.2.2 := by
  unfold outerTrisA at ht
  rcases Finset.mem_image.mp ht with ⟨idx, -, rfl⟩
  cases idx with
  | inl j =>
    have hj := j.isLt
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [triA]; rw [arcLen_upperTriA]; omega
    · dsimp only [triA]; rw [arcLen_upperTriA]; omega
    · dsimp only [triA, upperTriA]
      set s := j.val + 2
      have hsum : (k + 1 - s) / 2 + ((k + 1 - s) / 2 + s) = k ∨
          (k + 1 - s) / 2 + ((k + 1 - s) / 2 + s) = k + 1 := by omega
      rcases hsum with h | h
      · left; rw [h, Nat.mod_eq_of_lt (by omega)]
      · right; rw [h, Nat.mod_eq_of_lt (by omega)]
  | inr j =>
    have hj := j.isLt
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [triA]; rw [arcLen_lowerTriA]; omega
    · dsimp only [triA]; rw [arcLen_lowerTriA]; omega
    · dsimp only [triA, lowerTriA, rot]
      set s := j.val + 2; set l := (3 * k + 2 - s) / 2
      have hmod : (l + (l + s) % (2 * k + 1)) % (2 * k + 1) = (2 * l + s) % (2 * k + 1) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rw [hmod]
      have hsum : 2 * l + s = k + (2 * k + 1) ∨ 2 * l + s = (k + 1) + (2 * k + 1) := by omega
      rcases hsum with h | h
      · left; rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · right; rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

def rotTri (k r : ℕ) (t : OuterTri k) : OuterTri k :=
  (rot k r t.1, rot k r t.2.1, rot k r t.2.2)

lemma rot_injective (k r : ℕ) : Function.Injective (rot k r) := by
  intro a b hab
  have hv := congrArg Fin.val hab; dsimp only [rot] at hv
  have ha := a.isLt; have hb := b.isLt
  have h2 : ((a.val + r) % (2 * k + 1) + (2 * k + 1 - r % (2 * k + 1))) % (2 * k + 1) =
            ((b.val + r) % (2 * k + 1) + (2 * k + 1 - r % (2 * k + 1))) % (2 * k + 1) := by rw [hv]
  have hcancel : ∀ x : ℕ, x < 2 * k + 1 →
      ((x + r) % (2 * k + 1) + (2 * k + 1 - r % (2 * k + 1))) % (2 * k + 1) = x := by
    intro x hx
    have hr := Nat.mod_lt r (show 0 < 2 * k + 1 by omega)
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hq : r = (2 * k + 1) * (r / (2 * k + 1)) + r % (2 * k + 1) := (Nat.div_add_mod _ _).symm
    have heq : x + r + (2 * k + 1 - r % (2 * k + 1)) = x + (2 * k + 1) * (r / (2 * k + 1) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  rw [hcancel a.val ha, hcancel b.val hb] at h2
  exact Fin.ext h2

lemma rotTri_injective (k r : ℕ) : Function.Injective (rotTri k r) := by
  intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h; dsimp only [rotTri] at h
  have h1 := rot_injective k r (congrArg Prod.fst h)
  have h2 := rot_injective k r (congrArg (fun p => p.2.1) h)
  have h3 := rot_injective k r (congrArg (fun p => p.2.2) h)
  subst h1; subst h2; subst h3; rfl

def outerTrisB (k : ℕ) (hk : 2 ≤ k) : Finset (OuterTri k) :=
  (outerTrisA k hk).image (rotTri k (shiftR k))

lemma outerTrisB_card (k : ℕ) (hk : 2 ≤ k) : (outerTrisB k hk).card = 2 * k - 2 := by
  unfold outerTrisB
  rw [Finset.card_image_of_injective _ (rotTri_injective k (shiftR k)), outerTrisA_card]

lemma outerTrisB_mem_inCB (k : ℕ) (hk : 2 ≤ k) (t : OuterTri k) (ht : t ∈ outerTrisB k hk) :
    inCB k t.1 t.2.2 := by
  unfold outerTrisB at ht
  rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
  exact (inCB_rot_iff k s.1 s.2.2).mpr (outerTrisA_mem_inCA k hk s hs)

/-- **Hypothesis-Free Explicit Lower Bound on `C_{2k+1}`**:
    Every flip path from the explicit zigzag `outerTrisA k` to its rotation `outerTrisB k`
    has length `≥ 2 * (2k + 1) - 6`! -/
theorem odd_central_explicit_lower_bound (k : ℕ) (hk : 2 ≤ k)
    {L : ℕ} (hpath : FlipPath k L (outerTrisA k hk) (outerTrisB k hk)) :
    2 * (2 * k + 1) - 6 ≤ L :=
  odd_central_flip_distance_lower_bound k hk (outerTrisA k hk) (outerTrisB k hk)
    (outerTrisA_card k hk) (outerTrisB_card k hk)
    (outerTrisA_mem_inCA k hk) (outerTrisB_mem_inCB k hk) hpath

/-! ### Property `B` for `C_{2k+1}` (Proposition 5) -/

def adjOuterA (k : ℕ) (v w : Fin (2 * k + 1)) : Prop :=
  arcLen k v w = 1 ∨ arcLen k w v = 1 ∨ inCA k v w ∨ inCA k w v

def adjOuterB (k : ℕ) (v w : Fin (2 * k + 1)) : Prop :=
  arcLen k v w = 1 ∨ arcLen k w v = 1 ∨ inCB k v w ∨ inCB k w v

def triContainsCenter (k : ℕ) (v x y : Fin (2 * k + 1)) : Prop :=
  (1 ≤ arcLen k v x ∧ arcLen k v x ≤ k ∧
   k + 1 ≤ arcLen k v y ∧ arcLen k v y ≤ 2 * k ∧
   arcLen k v y - arcLen k v x ≤ k) ∨
  (1 ≤ arcLen k v y ∧ arcLen k v y ≤ k ∧
   k + 1 ≤ arcLen k v x ∧ arcLen k v x ≤ 2 * k ∧
   arcLen k v x - arcLen k v y ≤ k)

lemma arcLen_rot_self (k s : ℕ) (v : Fin (2 * k + 1)) (hs : s < 2 * k + 1) :
    arcLen k v (rot k s v) = s := by
  unfold arcLen rot; dsimp only
  have hv := v.isLt
  by_cases hle : v.val + s < 2 * k + 1
  · rw [Nat.mod_eq_of_lt hle]
    have : v.val + s + (2 * k + 1) - v.val = s + (2 * k + 1) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  · have hm : (v.val + s) % (2 * k + 1) = v.val + s - (2 * k + 1) := by
      have : v.val + s = (v.val + s - (2 * k + 1)) + (2 * k + 1) := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    have : v.val + s - (2 * k + 1) + (2 * k + 1) - v.val = s := by omega
    rw [this, Nat.mod_eq_of_lt hs]

lemma arcLen_rot_rev (k s : ℕ) (v : Fin (2 * k + 1)) (hs1 : 1 ≤ s) (hs2 : s < 2 * k + 1) :
    arcLen k (rot k s v) v = 2 * k + 1 - s := by
  unfold arcLen rot; dsimp only
  have hv := v.isLt
  by_cases hle : v.val + s < 2 * k + 1
  · rw [Nat.mod_eq_of_lt hle]
    have : v.val + (2 * k + 1) - (v.val + s) = 2 * k + 1 - s := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · have hm : (v.val + s) % (2 * k + 1) = v.val + s - (2 * k + 1) := by
      have : v.val + s = (v.val + s - (2 * k + 1)) + (2 * k + 1) := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    have : v.val + (2 * k + 1) - (v.val + s - (2 * k + 1)) = (2 * k + 1 - s) + (2 * k + 1) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma sum_rot_self (k d : ℕ) (v : Fin (2 * k + 1)) :
    (v.val + (rot k d v).val) % (2 * k + 1) = (2 * v.val + d) % (2 * k + 1) := by
  unfold rot; dsimp only; rw [mod_add_val]; congr 1; omega

lemma adjOuterA_of_sum (k : ℕ) (v : Fin (2 * k + 1)) (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * k)
    (hsum : (2 * v.val + d) % (2 * k + 1) = k ∨ (2 * v.val + d) % (2 * k + 1) = k + 1) :
    adjOuterA k v (rot k d v) := by
  unfold adjOuterA inCA
  have h1 := arcLen_rot_self k d v (by omega)
  have h2 := arcLen_rot_rev k d v hd1 (by omega)
  have hs : (v.val + (rot k d v).val) % (2 * k + 1) = k ∨
      (v.val + (rot k d v).val) % (2 * k + 1) = k + 1 := by
    rw [sum_rot_self]; exact hsum
  by_cases hd_eq1 : d = 1
  · exact Or.inl (by omega)
  · by_cases hd_eq2k : d = 2 * k
    · exact Or.inr (Or.inl (by omega))
    · by_cases hdk : d ≤ k
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hs⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩))
        rw [Nat.add_comm]; exact hs

lemma adjOuterB_of_sum (k : ℕ) (v : Fin (2 * k + 1)) (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * k)
    (hsum : (2 * v.val + d) % (2 * k + 1) = (if k % 2 = 0 then 2 * k else 0) ∨
            (2 * v.val + d) % (2 * k + 1) = (if k % 2 = 0 then 0 else 1)) :
    adjOuterB k v (rot k d v) := by
  unfold adjOuterB inCB
  have h1 := arcLen_rot_self k d v (by omega)
  have h2 := arcLen_rot_rev k d v hd1 (by omega)
  have hs : (v.val + (rot k d v).val) % (2 * k + 1) = (if k % 2 = 0 then 2 * k else 0) ∨
      (v.val + (rot k d v).val) % (2 * k + 1) = (if k % 2 = 0 then 0 else 1) := by
    rw [sum_rot_self]; exact hsum
  by_cases hd_eq1 : d = 1
  · exact Or.inl (by omega)
  · by_cases hd_eq2k : d = 2 * k
    · exact Or.inr (Or.inl (by omega))
    · by_cases hdk : d ≤ k
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hs⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩))
        rw [Nat.add_comm]; exact hs

/-- **Proposition 5 (Property `B` on `C_{2k+1}`)**:
    For every `k ≥ 2` and every vertex `v : Fin (2 * k + 1)`, there exist outer neighbors
    `xA` in `T_A` and `xB` in `T_B` such that `p ∈ int(△(v, xA, xB))`. -/
theorem odd_central_property_B (k : ℕ) (hk : 2 ≤ k) (v : Fin (2 * k + 1)) :
    ∃ xA xB : Fin (2 * k + 1),
      adjOuterA k v xA ∧ adjOuterB k v xB ∧ triContainsCenter k v xA xB := by
  have hv := v.isLt
  set s := (k + 2 * (2 * k + 1) - 2 * v.val) % (2 * k + 1)
  have hs_lt : s < 2 * k + 1 := Nat.mod_lt _ (by omega)
  have h2vs : (2 * v.val + s) % (2 * k + 1) = k := by
    have : 2 * v.val + (k + 2 * (2 * k + 1) - 2 * v.val) = k + 2 * (2 * k + 1) := by omega
    rw [show s = (k + 2 * (2 * k + 1) - 2 * v.val) % (2 * k + 1) from rfl,
        mod_add_val, this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hshift : ∀ δ : ℕ, (2 * v.val + (s + δ)) % (2 * k + 1) = (k + δ) % (2 * k + 1) := by
    intro δ
    rw [← Nat.add_assoc, Nat.add_mod, h2vs, mod_add_val]
  by_cases hs0 : s = 0
  · refine ⟨rot k 1 v, rot k (k + 1) v, ?_, ?_, ?_⟩
    · exact Or.inl (arcLen_rot_self k 1 v (by omega))
    · apply adjOuterB_of_sum k v (k + 1) (by omega) (by omega)
      have h0 := hshift (k + 1); rw [hs0, Nat.zero_add] at h0
      have : (k + (k + 1)) % (2 * k + 1) = 0 := by
        have : k + (k + 1) = 0 + (2 * k + 1) := by omega
        rw [this, Nat.add_mod_right]; simp
      rw [h0, this]; split_ifs <;> simp
    · left
      rw [arcLen_rot_self k 1 v (by omega), arcLen_rot_self k (k + 1) v (by omega)]; omega
  · by_cases hsk1 : s ≤ k - 1
    · by_cases heven : k % 2 = 0
      · refine ⟨rot k s v, rot k (s + k) v, ?_, ?_, ?_⟩
        · exact adjOuterA_of_sum k v s (by omega) (by omega) (Or.inl h2vs)
        · apply adjOuterB_of_sum k v (s + k) (by omega) (by omega)
          rw [hshift k]; simp only [heven, ↓reduceIte]
          left; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · left
          rw [arcLen_rot_self k s v (by omega), arcLen_rot_self k (s + k) v (by omega)]; omega
      · refine ⟨rot k (s + 1) v, rot k (s + (k + 1)) v, ?_, ?_, ?_⟩
        · apply adjOuterA_of_sum k v (s + 1) (by omega) (by omega)
          rw [hshift 1]; right; exact Nat.mod_eq_of_lt (by omega)
        · apply adjOuterB_of_sum k v (s + (k + 1)) (by omega) (by omega)
          rw [hshift (k + 1)]; simp only [heven, ↓reduceIte]
          left
          have : k + (k + 1) = 0 + (2 * k + 1) := by omega
          rw [this, Nat.add_mod_right]; simp
        · left
          rw [arcLen_rot_self k (s + 1) v (by omega), arcLen_rot_self k (s + (k + 1)) v (by omega)]
          omega
    · by_cases hsk : s = k
      · refine ⟨rot k k v, rot k (2 * k) v, ?_, ?_, ?_⟩
        · exact adjOuterA_of_sum k v k (by omega) (by omega) (Or.inl (by rw [hsk] at h2vs; exact h2vs))
        · exact Or.inr (Or.inl (by rw [arcLen_rot_rev k (2 * k) v (by omega) (by omega)]; omega))
        · left
          rw [arcLen_rot_self k k v (by omega), arcLen_rot_self k (2 * k) v (by omega)]; omega
      · refine ⟨rot k s v, rot k (s - k) v, ?_, ?_, ?_⟩
        · exact adjOuterA_of_sum k v s (by omega) (by omega) (Or.inl h2vs)
        · apply adjOuterB_of_sum k v (s - k) (by omega) (by omega)
          have hsub : (2 * v.val + (s - k)) % (2 * k + 1) = 0 := by
            have h1 := hshift (k + 1)
            have h2 : (2 * v.val + (s - k)) + (2 * k + 1) = 2 * v.val + (s + (k + 1)) := by omega
            rw [← Nat.add_mod_right (2 * v.val + (s - k)) (2 * k + 1), h2, h1]
            have : k + (k + 1) = 0 + (2 * k + 1) := by omega
            rw [this, Nat.add_mod_right]; simp
          rw [hsub]; split_ifs <;> simp
        · right
          rw [arcLen_rot_self k s v (by omega), arcLen_rot_self k (s - k) v (by omega)]; omega

end PuncturedFlip.OddCentral
