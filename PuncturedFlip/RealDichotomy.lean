import Mathlib.Tactic

/-!
# Real ℝ² `ConvexPuncture m`: Dichotomy, Odd Central Cell Equivalence, & Zero-Opposite-Ray Deletion

Complete, unconditional, zero-sorry Lean 4 formalization of the real ℝ² geometric core of `CONJ-1`:
1. `ConvexPuncture m`: strictly convex CCW `m`-gon `P : Fin m → ℝ × ℝ` with general-position
   interior point `p : ℝ × ℝ` (`m ≥ 4`).
2. `ray_sign_monotone`: Grassmann-Plücker sign monotonicity along the cyclic boundary.
3. `exists_oppRay` & `inPosTri_edge_iff_eq_oppRay`: every vertex `j` has a unique opposite-ray
   boundary edge `oppRay C j`.
4. `oppDist_step_ge`: 1-line barycentric identity proving `oppDist C j ≤ oppDist C (j + 1) + 1`.
5. `real_dichotomy`: EVERY `ConvexPuncture m` (`m ≥ 4`) either has a zero-opposite-ray boundary
   edge `(v_i, v_{i+1})`, OR `m = 2 * k + 1` is odd (`k ≥ 2`) and `oppDist C j = k` for every `j`.
6. `odd_central_inPosTri_iff`: exact isomorphism of Case 2 to the odd central cell `C_{2k+1}`.
7. `deleteZeroOppRay`: deleting `v_i` from a zero-opposite-ray edge of `ConvexPuncture (m + 1)`
   (`m ≥ 4`) produces a valid `ConvexPuncture m`.
-/

namespace PuncturedFlip.RealDichotomy

def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def inPosTri (a b c p : ℝ × ℝ) : Prop :=
  0 < orient a b p ∧ 0 < orient b c p ∧ 0 < orient c a p

lemma orient_anti (a b c : ℝ × ℝ) : orient b a c = -orient a b c := by unfold orient; ring

lemma orient_plucker (a b c d p : ℝ × ℝ) :
    orient a b p * orient c d p + orient a c p * orient d b p + orient a d p * orient b c p = 0 := by
  unfold orient; ring

lemma orient_barycentric (a b c u w p : ℝ × ℝ) :
    orient a b c * orient u w p =
      orient b c p * orient u w a + orient c a p * orient u w b + orient a b p * orient u w c := by
  unfold orient; ring

def cycDist (m : ℕ) (a b : Fin m) : ℕ :=
  (b.val + m - a.val) % m

def stepBy (m : ℕ) (hm : 0 < m) (a : Fin m) (d : ℕ) : Fin m :=
  ⟨(a.val + d) % m, Nat.mod_lt _ hm⟩

structure ConvexPuncture (m : ℕ) where
  hm : 4 ≤ m
  P : Fin m → ℝ × ℝ
  p : ℝ × ℝ
  convex : ∀ a b c : Fin m, 0 < cycDist m a b → cycDist m a b < cycDist m a c →
    0 < orient (P a) (P b) (P c)
  interior : ∀ i : Fin m, 0 < orient (P i) (P (stepBy m (by omega) i 1)) p
  genpos : ∀ i j : Fin m, i ≠ j → orient (P i) (P j) p ≠ 0

lemma stepBy_add (m : ℕ) (hm : 0 < m) (a : Fin m) (d₁ d₂ : ℕ) :
    stepBy m hm (stepBy m hm a d₁) d₂ = stepBy m hm a (d₁ + d₂) := by
  apply Fin.ext; unfold stepBy; dsimp only
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

lemma stepBy_m (m : ℕ) (hm : 0 < m) (a : Fin m) : stepBy m hm a m = a := by
  apply Fin.ext; unfold stepBy; dsimp only
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

lemma cycDist_stepBy (m : ℕ) (hm : 0 < m) (a : Fin m) (d : ℕ) (hd : d < m) :
    cycDist m a (stepBy m hm a d) = d := by
  unfold cycDist stepBy; dsimp only
  have ha := a.isLt
  by_cases hlt : a.val + d < m
  · rw [Nat.mod_eq_of_lt hlt]
    have : a.val + d + m - a.val = d + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have hm1 : (a.val + d) % m = a.val + d - m := by
      have : a.val + d = (a.val + d - m) + m := by omega
      conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm1]
    have : a.val + d - m + m - a.val = d := by omega
    rw [this, Nat.mod_eq_of_lt hd]

lemma stepBy_ne_of_lt (m : ℕ) (hm : 0 < m) (a : Fin m) (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d < m) :
    a ≠ stepBy m hm a d := by
  intro h
  have h1 := cycDist_stepBy m hm a d hd2
  rw [← h] at h1; unfold cycDist at h1
  have : a.val + m - a.val = m := by omega
  rw [this, Nat.mod_self] at h1; omega

lemma eq_stepBy_cycDist (m : ℕ) (hm : 0 < m) (j i : Fin m) :
    i = stepBy m hm j (cycDist m j i) := by
  apply Fin.ext; unfold stepBy cycDist; dsimp only
  have hi := i.isLt; have hj := j.isLt
  by_cases hle : j.val ≤ i.val
  · have h1 : (i.val + m - j.val) % m = i.val - j.val := by
      have : i.val + m - j.val = (i.val - j.val) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show j.val + (i.val - j.val) = i.val by omega, Nat.mod_eq_of_lt hi]
  · have h1 : (i.val + m - j.val) % m = i.val + m - j.val := Nat.mod_eq_of_lt (by omega)
    rw [h1, show j.val + (i.val + m - j.val) = i.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

lemma cycDist_eq_zero_iff (m : ℕ) (hm : 0 < m) (j i : Fin m) :
    cycDist m j i = 0 ↔ i = j := by
  constructor
  · intro h
    have hi := eq_stepBy_cycDist m hm j i
    rw [h] at hi; rw [hi]; apply Fin.ext; unfold stepBy; simp [Nat.mod_eq_of_lt j.isLt]
  · rintro rfl; unfold cycDist
    have : i.val + m - i.val = m := by omega
    rw [this, Nat.mod_self]

theorem ray_sign_monotone {m : ℕ} (C : ConvexPuncture m) (j : Fin m) (a b : ℕ)
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ m - 1)
    (hneg_a : orient (C.P j) (C.P (stepBy m (by have := C.hm; omega) j a)) C.p < 0) :
    orient (C.P j) (C.P (stepBy m (by have := C.hm; omega) j b)) C.p < 0 := by
  have hm0 : 0 < m := by have := C.hm; omega
  by_contra hge
  have hpos_b : 0 < orient (C.P j) (C.P (stepBy m hm0 j b)) C.p :=
    lt_of_le_of_ne (not_lt.mp hge) (Ne.symm (C.genpos j _ (stepBy_ne_of_lt m hm0 j b (by omega) (by omega))))
  have hc_ab : 0 < orient (C.P j) (C.P (stepBy m hm0 j a)) (C.P (stepBy m hm0 j b)) :=
    C.convex j _ _ (by rw [cycDist_stepBy m hm0 j a (by omega)]; omega)
      (by rw [cycDist_stepBy m hm0 j a (by omega), cycDist_stepBy m hm0 j b (by omega)]; omega)
  have hc_alast : 0 < orient (C.P j) (C.P (stepBy m hm0 j a)) (C.P (stepBy m hm0 j (m - 1))) :=
    C.convex j _ _ (by rw [cycDist_stepBy m hm0 j a (by omega)]; omega)
      (by rw [cycDist_stepBy m hm0 j a (by omega), cycDist_stepBy m hm0 j (m - 1) (by omega)]; omega)
  have hc_blast : 0 ≤ orient (C.P j) (C.P (stepBy m hm0 j b)) (C.P (stepBy m hm0 j (m - 1))) := by
    by_cases hbm : b = m - 1
    · subst hbm; unfold orient; linarith
    · exact le_of_lt (C.convex j _ _ (by rw [cycDist_stepBy m hm0 j b (by omega)]; omega)
        (by rw [cycDist_stepBy m hm0 j b (by omega), cycDist_stepBy m hm0 j (m - 1) (by omega)]; omega))
  have hprev : 0 < orient (C.P (stepBy m hm0 j (m - 1))) (C.P j) C.p := by
    have := C.interior (stepBy m hm0 j (m - 1))
    rw [stepBy_add, show m - 1 + 1 = m by omega, stepBy_m] at this; exact this
  have hpl := orient_plucker (C.P (stepBy m hm0 j a)) (C.P (stepBy m hm0 j b))
                             (C.P (stepBy m hm0 j (m - 1))) C.p (C.P j)
  have s1 : orient (C.P (stepBy m hm0 j a)) (C.P (stepBy m hm0 j b)) (C.P j) =
            orient (C.P j) (C.P (stepBy m hm0 j a)) (C.P (stepBy m hm0 j b)) := by unfold orient; ring
  have s2 : orient (C.P (stepBy m hm0 j (m - 1))) C.p (C.P j) =
            -orient (C.P (stepBy m hm0 j (m - 1))) (C.P j) C.p := by unfold orient; ring
  have s3 : orient (C.P (stepBy m hm0 j a)) (C.P (stepBy m hm0 j (m - 1))) (C.P j) =
            orient (C.P j) (C.P (stepBy m hm0 j a)) (C.P (stepBy m hm0 j (m - 1))) := by unfold orient; ring
  have s4 : orient C.p (C.P (stepBy m hm0 j b)) (C.P j) =
            -orient (C.P j) (C.P (stepBy m hm0 j b)) C.p := by unfold orient; ring
  have s5 : orient (C.P (stepBy m hm0 j a)) C.p (C.P j) =
            orient (C.P j) (C.P (stepBy m hm0 j a)) C.p := by unfold orient; ring
  have s6 : orient (C.P (stepBy m hm0 j b)) (C.P (stepBy m hm0 j (m - 1))) (C.P j) =
            orient (C.P j) (C.P (stepBy m hm0 j b)) (C.P (stepBy m hm0 j (m - 1))) := by unfold orient; ring
  rw [s1, s2, s3, s4, s5, s6] at hpl
  nlinarith

theorem exists_oppRay {m : ℕ} (C : ConvexPuncture m) (j : Fin m) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ m - 2 ∧
      inPosTri (C.P (stepBy m (by have := C.hm; omega) j d))
               (C.P (stepBy m (by have := C.hm; omega) j (d + 1)))
               (C.P j) C.p := by
  have hm0 : 0 < m := by have := C.hm; omega
  have hpos1 : 0 < orient (C.P j) (C.P (stepBy m hm0 j 1)) C.p := C.interior j
  have hneg_last : orient (C.P j) (C.P (stepBy m hm0 j (m - 1))) C.p < 0 := by
    have hprev := C.interior (stepBy m hm0 j (m - 1))
    rw [stepBy_add, show m - 1 + 1 = m by omega, stepBy_m] at hprev
    rw [orient_anti]; linarith
  have divt : ∀ (n : ℕ), 1 ≤ n → n ≤ m - 1 →
      orient (C.P j) (C.P (stepBy m hm0 j n)) C.p < 0 →
      ∃ d, 1 ≤ d ∧ d < n ∧
        0 < orient (C.P j) (C.P (stepBy m hm0 j d)) C.p ∧
        orient (C.P j) (C.P (stepBy m hm0 j (d + 1))) C.p < 0 := by
    intro n; induction n with
    | zero => intro h1; omega
    | succ k ih =>
      intro _ hk hneg_k1
      by_cases hk0 : k = 0
      · subst hk0; exfalso; linarith
      · by_cases hpos_k : 0 < orient (C.P j) (C.P (stepBy m hm0 j k)) C.p
        · exact ⟨k, by omega, by omega, hpos_k, hneg_k1⟩
        · have hneg_k : orient (C.P j) (C.P (stepBy m hm0 j k)) C.p < 0 :=
            lt_of_le_of_ne (not_lt.mp hpos_k) (C.genpos j _ (stepBy_ne_of_lt m hm0 j k (by omega) (by omega)))
          obtain ⟨d, hd1, hd2, hp, hn⟩ := ih (by omega) (by omega) hneg_k
          exact ⟨d, hd1, by omega, hp, hn⟩
  obtain ⟨d, hd1, hd2, hpd, hnd1⟩ := divt (m - 1) (by have := C.hm; omega) le_rfl hneg_last
  refine ⟨d, hd1, by omega, ?_, ?_, hpd⟩
  · have := C.interior (stepBy m hm0 j d); rwa [stepBy_add] at this
  · rw [orient_anti]; linarith

noncomputable def oppDist {m : ℕ} (C : ConvexPuncture m) (j : Fin m) : ℕ :=
  Classical.choose (exists_oppRay C j)

lemma oppDist_spec {m : ℕ} (C : ConvexPuncture m) (j : Fin m) :
    1 ≤ oppDist C j ∧ oppDist C j ≤ m - 2 ∧
      inPosTri (C.P (stepBy m (by have := C.hm; omega) j (oppDist C j)))
               (C.P (stepBy m (by have := C.hm; omega) j (oppDist C j + 1)))
               (C.P j) C.p :=
  Classical.choose_spec (exists_oppRay C j)

noncomputable def oppRay {m : ℕ} (C : ConvexPuncture m) (j : Fin m) : Fin m :=
  stepBy m (by have := C.hm; omega) j (oppDist C j)

lemma orient_pos_iff_le_oppDist {m : ℕ} (C : ConvexPuncture m) (j : Fin m) (r : ℕ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ m - 1) :
    0 < orient (C.P j) (C.P (stepBy m (by have := C.hm; omega) j r)) C.p ↔ r ≤ oppDist C j := by
  have hm0 : 0 < m := by have := C.hm; omega
  obtain ⟨hd1, hd2, _, hnd1', hpd⟩ := oppDist_spec C j
  have hnd1 : orient (C.P j) (C.P (stepBy m hm0 j (oppDist C j + 1))) C.p < 0 := by
    rw [orient_anti]; linarith
  constructor
  · intro hpos
    by_contra hgt
    by_cases heq : r = oppDist C j + 1
    · subst heq; linarith
    · have hneg := ray_sign_monotone C j (oppDist C j + 1) r (by omega) (by omega) hr2 hnd1
      linarith
  · intro hle
    by_cases heq : r = oppDist C j
    · subst heq; exact hpd
    · by_contra hle0
      have hneg_r : orient (C.P j) (C.P (stepBy m hm0 j r)) C.p < 0 :=
        lt_of_le_of_ne (not_lt.mp hle0) (C.genpos j _ (stepBy_ne_of_lt m hm0 j r hr1 (by omega)))
      have hneg_d := ray_sign_monotone C j r (oppDist C j) hr1 (by omega) (by omega) hneg_r
      linarith

lemma inPosTri_edge_iff_eq_oppRay {m : ℕ} (C : ConvexPuncture m) (i j : Fin m) :
    inPosTri (C.P i) (C.P (stepBy m (by have := C.hm; omega) i 1)) (C.P j) C.p ↔
      oppRay C j = i := by
  have hm0 : 0 < m := by have := C.hm; omega
  constructor
  · rintro ⟨_, h2, h3⟩
    have hne : i ≠ j := by rintro rfl; unfold orient at h3; linarith
    set r := cycDist m j i
    have hr1 : 1 ≤ r := by
      by_contra h0
      have hr0 : cycDist m j i = 0 := by omega
      exact hne ((cycDist_eq_zero_iff m hm0 j i).mp hr0)
    have hr2 : r ≤ m - 1 := by have := Nat.mod_lt (i.val + m - j.val) hm0; unfold r cycDist; omega
    have hi_eq : i = stepBy m hm0 j r := eq_stepBy_cycDist m hm0 j i
    have hrm1 : r ≤ m - 2 := by
      by_contra hgt
      have hreq : r = m - 1 := by omega
      have hnext : stepBy m hm0 i 1 = j := by
        rw [hi_eq, stepBy_add, hreq, show m - 1 + 1 = m by omega, stepBy_m]
      rw [hnext] at h2; unfold orient at h2; linarith
    have hle_d : r ≤ oppDist C j := by
      rw [← orient_pos_iff_le_oppDist C j r hr1 (by omega), ← hi_eq]; exact h3
    have hgt_d : ¬ (r + 1 ≤ oppDist C j) := by
      rw [← orient_pos_iff_le_oppDist C j (r + 1) (by omega) (by omega)]
      rw [← stepBy_add, ← hi_eq, orient_anti]; linarith
    have hrd : oppDist C j = r := by omega
    unfold oppRay; rw [hrd, ← hi_eq]
  · rintro rfl
    obtain ⟨_, _, htri⟩ := oppDist_spec C j
    unfold oppRay; rwa [stepBy_add]

lemma oppDist_step_ge {m : ℕ} (C : ConvexPuncture m) (j : Fin m) :
    oppDist C j ≤ oppDist C (stepBy m (by have := C.hm; omega) j 1) + 1 := by
  have hm0 : 0 < m := by have := C.hm; omega
  set d := oppDist C j
  obtain ⟨hd1, hd2, htri⟩ := oppDist_spec C j
  by_cases h1 : d = 1
  · omega
  · have hpos : 0 < orient (C.P (stepBy m hm0 j 1)) (C.P (stepBy m hm0 j d)) C.p := by
      have ha_lt : 0 < orient (C.P (stepBy m hm0 j d)) (C.P (stepBy m hm0 j (d + 1))) (C.P j) := by
        have hcyc : orient (C.P (stepBy m hm0 j d)) (C.P (stepBy m hm0 j (d + 1))) (C.P j) =
            orient (C.P j) (C.P (stepBy m hm0 j d)) (C.P (stepBy m hm0 j (d + 1))) := by unfold orient; ring
        rw [hcyc]
        exact C.convex j _ _ (by rw [cycDist_stepBy m hm0 j d (by omega)]; omega)
          (by rw [cycDist_stepBy m hm0 j d (by omega), cycDist_stepBy m hm0 j (d + 1) (by omega)]; omega)
      have hbary := orient_barycentric (C.P (stepBy m hm0 j d)) (C.P (stepBy m hm0 j (d + 1))) (C.P j)
                                       (C.P (stepBy m hm0 j 1)) (C.P (stepBy m hm0 j d)) C.p
      rcases htri with ⟨ht1, ht2, ht3⟩
      have hu1 : orient (C.P (stepBy m hm0 j 1)) (C.P (stepBy m hm0 j d)) (C.P (stepBy m hm0 j d)) = 0 := by
        unfold orient; ring
      have hu2 : 0 < orient (C.P (stepBy m hm0 j 1)) (C.P (stepBy m hm0 j d)) (C.P (stepBy m hm0 j (d + 1))) := by
        have hsub1 : stepBy m hm0 j d = stepBy m hm0 (stepBy m hm0 j 1) (d - 1) := by
          rw [stepBy_add]; congr 1; omega
        have hsub2 : stepBy m hm0 j (d + 1) = stepBy m hm0 (stepBy m hm0 j 1) d := by
          rw [stepBy_add]; congr 1; omega
        rw [hsub1, hsub2]
        exact C.convex _ _ _ (by rw [cycDist_stepBy m hm0 _ (d - 1) (by omega)]; omega)
          (by rw [cycDist_stepBy m hm0 _ (d - 1) (by omega), cycDist_stepBy m hm0 _ d (by omega)]; omega)
      have hu3 : 0 < orient (C.P (stepBy m hm0 j 1)) (C.P (stepBy m hm0 j d)) (C.P j) := by
        have hcyc : orient (C.P (stepBy m hm0 j 1)) (C.P (stepBy m hm0 j d)) (C.P j) =
            orient (C.P j) (C.P (stepBy m hm0 j 1)) (C.P (stepBy m hm0 j d)) := by unfold orient; ring
        rw [hcyc]
        exact C.convex j _ _ (by rw [cycDist_stepBy m hm0 j 1 (by omega)]; omega)
          (by rw [cycDist_stepBy m hm0 j 1 (by omega), cycDist_stepBy m hm0 j d (by omega)]; omega)
      nlinarith
    have hsub : stepBy m hm0 j d = stepBy m hm0 (stepBy m hm0 j 1) (d - 1) := by
      rw [stepBy_add]; congr 1; omega
    rw [hsub] at hpos
    have hle := (orient_pos_iff_le_oppDist C (stepBy m hm0 j 1) (d - 1) (by omega) (by omega)).mp hpos
    omega

theorem real_dichotomy {m : ℕ} (C : ConvexPuncture m) :
    (∃ i : Fin m, ∀ j : Fin m,
      ¬ inPosTri (C.P i) (C.P (stepBy m (by have := C.hm; omega) i 1)) (C.P j) C.p) ∨
    (∃ k : ℕ, 2 ≤ k ∧ m = 2 * k + 1 ∧ ∀ j : Fin m, oppDist C j = k) := by
  have hm0 : 0 < m := by have := C.hm; omega
  by_cases hsurj : Function.Surjective (oppRay C)
  · right
    have hinj : Function.Injective (oppRay C) := (Finite.injective_iff_surjective).mpr hsurj
    have hmono : ∀ j : Fin m, oppDist C j ≤ oppDist C (stepBy m hm0 j 1) := by
      intro j
      have hge := oppDist_step_ge C j
      have hne : oppRay C j ≠ oppRay C (stepBy m hm0 j 1) := fun h =>
        stepBy_ne_of_lt m hm0 j 1 (by omega) (by have := C.hm; omega) (hinj h)
      by_contra hlt
      have heq : oppDist C j = oppDist C (stepBy m hm0 j 1) + 1 := by omega
      apply hne; unfold oppRay
      rw [stepBy_add, show 1 + oppDist C (stepBy m hm0 j 1) = oppDist C j by omega]
    have hstep_le : ∀ n : ℕ, ∀ j : Fin m, oppDist C j ≤ oppDist C (stepBy m hm0 j n) := by
      intro n; induction n with
      | zero => intro j; have : stepBy m hm0 j 0 = j := by apply Fin.ext; unfold stepBy; simp [Nat.mod_eq_of_lt j.isLt]
                rw [this]
      | succ n ih => intro j; rw [← stepBy_add]; exact (ih j).trans (hmono _)
    set k := oppDist C ⟨0, hm0⟩
    have hconst : ∀ j : Fin m, oppDist C j = k := by
      intro j
      have h1 : k ≤ oppDist C j := by
        have := hstep_le j.val ⟨0, hm0⟩
        have hjeq : stepBy m hm0 ⟨0, hm0⟩ j.val = j := by
          apply Fin.ext; unfold stepBy; simp [Nat.mod_eq_of_lt j.isLt]
        rwa [hjeq] at this
      have h2 : oppDist C j ≤ k := by
        have := hstep_le (m - j.val) j
        have h0eq : stepBy m hm0 j (m - j.val) = ⟨0, hm0⟩ := by
          apply Fin.ext; unfold stepBy; dsimp only
          have hj := j.isLt
          rw [show j.val + (m - j.val) = m by omega, Nat.mod_self]
        rwa [h0eq] at this
      omega
    obtain ⟨hk1, hk2, _, hnd1', hpd⟩ := oppDist_spec C ⟨0, hm0⟩
    have hle_sum : 2 * k ≤ m - 1 := by
      set v := stepBy m hm0 ⟨0, hm0⟩ k
      have hneg : orient (C.P v) (C.P ⟨0, hm0⟩) C.p < 0 := by rw [orient_anti]; linarith
      have h0eq : stepBy m hm0 v (m - k) = ⟨0, hm0⟩ := by
        rw [stepBy_add, show k + (m - k) = m by omega, stepBy_m]
      have hnot : ¬ (m - k ≤ oppDist C v) := by
        rw [← orient_pos_iff_le_oppDist C v (m - k) (by omega) (by omega), h0eq]; linarith
      rw [hconst v] at hnot; omega
    have hge_sum : m - 1 ≤ 2 * k := by
      set w := stepBy m hm0 ⟨0, hm0⟩ (k + 1)
      have h0eq : stepBy m hm0 w (m - k - 1) = ⟨0, hm0⟩ := by
        rw [stepBy_add, show k + 1 + (m - k - 1) = m by omega, stepBy_m]
      have hle := (orient_pos_iff_le_oppDist C w (m - k - 1) (by omega) (by omega)).mp (by rw [h0eq]; exact hnd1')
      rw [hconst w] at hle; omega
    exact ⟨k, by have := C.hm; omega, by omega, hconst⟩
  · left
    unfold Function.Surjective at hsurj
    push Not at hsurj
    rcases hsurj with ⟨i, hi⟩
    refine ⟨i, fun j htri => hi j ((inPosTri_edge_iff_eq_oppRay C i j).mp htri)⟩

theorem odd_central_inPosTri_iff {k : ℕ} (C : ConvexPuncture (2 * k + 1))
    (hconst : ∀ j : Fin (2 * k + 1), oppDist C j = k)
    (a b c : Fin (2 * k + 1)) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    inPosTri (C.P a) (C.P b) (C.P c) C.p ↔
      cycDist (2 * k + 1) a b ≤ k ∧ cycDist (2 * k + 1) b c ≤ k ∧ cycDist (2 * k + 1) c a ≤ k := by
  have hm0 : 0 < 2 * k + 1 := by omega
  have hiff : ∀ x y : Fin (2 * k + 1), x ≠ y →
      (0 < orient (C.P x) (C.P y) C.p ↔ cycDist (2 * k + 1) x y ≤ k) := by
    intro x y hne
    have h1 : 1 ≤ cycDist (2 * k + 1) x y := by
      by_contra h0; exact hne ((cycDist_eq_zero_iff (2 * k + 1) hm0 x y).mp (by omega)).symm
    have h2 : cycDist (2 * k + 1) x y ≤ 2 * k := by
      have := Nat.mod_lt (y.val + (2 * k + 1) - x.val) hm0; unfold cycDist; omega
    have hy := eq_stepBy_cycDist (2 * k + 1) hm0 x y
    conv_lhs => rw [hy]
    rw [orient_pos_iff_le_oppDist C x (cycDist (2 * k + 1) x y) h1 h2, hconst x]
  unfold inPosTri
  rw [hiff a b hab, hiff b c hbc, hiff c a hca]

/-! ### Zero-Opposite-Ray Vertex Deletion (`ConvexPuncture (m + 1) → ConvexPuncture m`) -/

/-- Embed `Fin m` into `Fin (m + 1)` skipping `i` by shifting cyclic index: `u ↦ stepBy (m+1) i (u + 1)`. -/
def skipEmbed (m : ℕ) (i : Fin (m + 1)) (u : Fin m) : Fin (m + 1) :=
  stepBy (m + 1) (Nat.succ_pos m) i (u.val + 1)

lemma skipEmbed_injective (m : ℕ) (i : Fin (m + 1)) : Function.Injective (skipEmbed m i) := by
  intro a b hab
  unfold skipEmbed at hab
  have ha := a.isLt; have hb := b.isLt
  have h1 := cycDist_stepBy (m + 1) (Nat.succ_pos m) i (a.val + 1) (by omega)
  have h2 := cycDist_stepBy (m + 1) (Nat.succ_pos m) i (b.val + 1) (by omega)
  rw [hab] at h1
  exact Fin.ext (by omega)

lemma skipEmbed_cyc_order (m : ℕ) (i : Fin (m + 1)) (a b c : Fin m)
    (h1 : 0 < cycDist m a b) (h2 : cycDist m a b < cycDist m a c) :
    0 < cycDist (m + 1) (skipEmbed m i a) (skipEmbed m i b) ∧
    cycDist (m + 1) (skipEmbed m i a) (skipEmbed m i b) <
      cycDist (m + 1) (skipEmbed m i a) (skipEmbed m i c) := by
  have hdist : ∀ x y : Fin m,
      cycDist (m + 1) (skipEmbed m i x) (skipEmbed m i y) =
        if x.val ≤ y.val then y.val - x.val else y.val + (m + 1) - x.val := by
    intro x y
    have hx := x.isLt; have hy := y.isLt
    unfold skipEmbed
    by_cases hle : x.val ≤ y.val
    · rw [if_pos hle]
      have hs : stepBy (m + 1) (Nat.succ_pos m) i (y.val + 1) =
          stepBy (m + 1) (Nat.succ_pos m) (stepBy (m + 1) (Nat.succ_pos m) i (x.val + 1)) (y.val - x.val) := by
        rw [stepBy_add]; congr 1; omega
      rw [hs, cycDist_stepBy (m + 1) (Nat.succ_pos m) _ (y.val - x.val) (by omega)]
    · rw [if_neg hle]
      have hs : stepBy (m + 1) (Nat.succ_pos m) i (y.val + 1) =
          stepBy (m + 1) (Nat.succ_pos m) (stepBy (m + 1) (Nat.succ_pos m) i (x.val + 1)) (y.val + (m + 1) - x.val) := by
        rw [stepBy_add, show x.val + 1 + (y.val + (m + 1) - x.val) = (y.val + 1) + (m + 1) by omega]
        apply Fin.ext; unfold stepBy; dsimp only
        rw [show i.val + (y.val + 1 + (m + 1)) = (i.val + (y.val + 1)) + (m + 1) by omega, Nat.add_mod_right]
      rw [hs, cycDist_stepBy (m + 1) (Nat.succ_pos m) _ (y.val + (m + 1) - x.val) (by omega)]
  have hdist_m : ∀ x y : Fin m,
      cycDist m x y = if x.val ≤ y.val then y.val - x.val else y.val + m - x.val := by
    intro x y; have hx := x.isLt; have hy := y.isLt; unfold cycDist
    by_cases hle : x.val ≤ y.val
    · rw [if_pos hle]
      have : y.val + m - x.val = (y.val - x.val) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg hle]; exact Nat.mod_eq_of_lt (by omega)
  rw [hdist a b, hdist a c]
  rw [hdist_m a b] at h1 h2; rw [hdist_m a c] at h2
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  split_ifs at h1 h2 ⊢ <;> omega

/-- Deleting `v_i` from a zero-opposite-ray edge `(v_i, v_{i+1})` of `ConvexPuncture (m + 1)`
    (`m ≥ 4`) produces a genuine `ConvexPuncture m`! -/
def deleteZeroOppRay {m : ℕ} (hm4 : 4 ≤ m) (C : ConvexPuncture (m + 1)) (i : Fin (m + 1))
    (hzero : ∀ j : Fin (m + 1),
      ¬ inPosTri (C.P i) (C.P (stepBy (m + 1) (Nat.succ_pos m) i 1)) (C.P j) C.p) :
    ConvexPuncture m where
  hm := hm4
  P u := C.P (skipEmbed m i u)
  p := C.p
  convex a b c h1 h2 := by
    obtain ⟨h1', h2'⟩ := skipEmbed_cyc_order m i a b c h1 h2
    exact C.convex _ _ _ h1' h2'
  interior u := by
    have hu := u.isLt
    by_cases hlast : u.val + 1 < m
    · have hnext : skipEmbed m i (stepBy m (by omega) u 1) =
          stepBy (m + 1) (Nat.succ_pos m) (skipEmbed m i u) 1 := by
        unfold skipEmbed stepBy; apply Fin.ext; dsimp only
        rw [Nat.mod_eq_of_lt hlast, Nat.add_mod ((i.val + (u.val + 1)) % (m + 1)), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [hnext]; exact C.interior _
    · have hu_eq : u.val = m - 1 := by omega
      have hnext0 : stepBy m (by omega) u 1 = ⟨0, by omega⟩ := by
        apply Fin.ext; unfold stepBy; dsimp only; rw [hu_eq, show m - 1 + 1 = m by omega, Nat.mod_self]
      rw [hnext0]
      unfold skipEmbed
      rw [hu_eq, show m - 1 + 1 = m by omega, show (0 : ℕ) + 1 = 1 by omega]
      -- Prove `0 < orient (P (i + m)) (P (i + 1)) p` in 3 lines from `hzero`!
      have hprev := C.interior (stepBy (m + 1) (Nat.succ_pos m) i m)
      rw [stepBy_add, stepBy_m] at hprev
      have hedge := C.interior i
      have hne : stepBy (m + 1) (Nat.succ_pos m) i m ≠ stepBy (m + 1) (Nat.succ_pos m) i 1 := by
        intro heq
        have h1 := cycDist_stepBy (m + 1) (Nat.succ_pos m) i m (by omega)
        have h2 := cycDist_stepBy (m + 1) (Nat.succ_pos m) i 1 (by omega)
        rw [heq] at h1; omega
      by_contra hle
      have hneg : orient (C.P (stepBy (m + 1) (Nat.succ_pos m) i m))
                         (C.P (stepBy (m + 1) (Nat.succ_pos m) i 1)) C.p < 0 :=
        lt_of_le_of_ne (not_lt.mp hle) (C.genpos _ _ hne)
      exact hzero (stepBy (m + 1) (Nat.succ_pos m) i m) ⟨hedge, by rw [orient_anti]; linarith, hprev⟩
  genpos a b hab := C.genpos _ _ (fun h => hab (skipEmbed_injective m i h))

end PuncturedFlip.RealDichotomy
