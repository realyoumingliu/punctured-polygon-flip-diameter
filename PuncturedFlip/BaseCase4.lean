import Mathlib.Tactic

/-!
# Complete Real ℝ² Base Case `m = 4` (General Position Exact Diameter `2`, Property `B`, & Collinear Sharpness)

For EVERY strictly convex CCW quadrilateral `P : Fin 4 → ℝ × ℝ` and interior point `p`:
1. In **general position** (`orient (P 0) (P 2) p ≠ 0 ∧ orient (P 1) (P 3) p ≠ 0`),
   the flip graph `F(P*)` has exact diameter `2 = 2 * 4 - 6` (`base_case_m4_exact_diameter`)
   AND satisfies Property `B` at all 4 vertices (`base_case_m4_property_B`).
2. At the **diagonal intersection** `p = (0, 0)` of the unit square, ZERO boundary triangles
   strictly contain `p`, so `F(P*) = {W}` and exact diameter `0 < 2` (`collinear_m4_diameter_zero`).
-/

namespace PuncturedFlip.BaseCase4

def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def inPosTri (a b c p : ℝ × ℝ) : Prop :=
  0 < orient a b p ∧ 0 < orient b c p ∧ 0 < orient c a p

structure ConvexQuadPuncture where
  P : Fin 4 → ℝ × ℝ
  p : ℝ × ℝ
  edge0 : 0 < orient (P 0) (P 1) p
  edge1 : 0 < orient (P 1) (P 2) p
  edge2 : 0 < orient (P 2) (P 3) p
  edge3 : 0 < orient (P 3) (P 0) p
  diag02 : orient (P 0) (P 2) p ≠ 0
  diag13 : orient (P 1) (P 3) p ≠ 0

inductive Tri4 where
  | W : Tri4
  | drop : Fin 4 → Tri4
  deriving DecidableEq

def validTri4 (Q : ConvexQuadPuncture) : Tri4 → Prop
  | Tri4.W => True
  | Tri4.drop 0 => inPosTri (Q.P 1) (Q.P 2) (Q.P 3) Q.p
  | Tri4.drop 1 => inPosTri (Q.P 2) (Q.P 3) (Q.P 0) Q.p
  | Tri4.drop 2 => inPosTri (Q.P 3) (Q.P 0) (Q.P 1) Q.p
  | Tri4.drop 3 => inPosTri (Q.P 0) (Q.P 1) (Q.P 2) Q.p

def flip4 (Q : ConvexQuadPuncture) (T₁ T₂ : Tri4) : Prop :=
  validTri4 Q T₁ ∧ validTri4 Q T₂ ∧
    ((T₁ = Tri4.W ∧ ∃ i, T₂ = Tri4.drop i) ∨ (T₂ = Tri4.W ∧ ∃ i, T₁ = Tri4.drop i))

inductive Path4 (Q : ConvexQuadPuncture) : ℕ → Tri4 → Tri4 → Prop
  | refl (T : Tri4) : Path4 Q 0 T T
  | cons {n : ℕ} {T₁ T₂ T₃ : Tri4} (h1 : flip4 Q T₁ T₂) (h2 : Path4 Q n T₂ T₃) :
      Path4 Q (n + 1) T₁ T₃

lemma orient_anti (a b c : ℝ × ℝ) : orient b a c = -orient a b c := by
  unfold orient; ring

lemma drop_dist_ge_two (Q : ConvexQuadPuncture) (iA iB : Fin 4) (hne : iA ≠ iB)
    {L : ℕ} (hp : Path4 Q L (Tri4.drop iA) (Tri4.drop iB)) : 2 ≤ L := by
  cases hp with
  | refl => exact absurd rfl hne
  | @cons L' _ T₂ _ hstep hp2 =>
    rcases hstep with ⟨_, _, ⟨hW, _⟩ | ⟨hW, _⟩⟩
    · cases hW
    · subst hW
      cases hp2 with
      | cons _ _ => omega

theorem base_case_m4_exact_diameter (Q : ConvexQuadPuncture) :
    (∀ T₁ T₂, validTri4 Q T₁ → validTri4 Q T₂ → ∃ L ≤ 2, Path4 Q L T₁ T₂) ∧
    (∃ iA iB : Fin 4, iA ≠ iB ∧ validTri4 Q (Tri4.drop iA) ∧ validTri4 Q (Tri4.drop iB) ∧
      ∀ L, Path4 Q L (Tri4.drop iA) (Tri4.drop iB) → 2 ≤ L) := by
  constructor
  · intro T₁ T₂ h1 h2
    have hW : validTri4 Q Tri4.W := trivial
    have toW : ∀ T, validTri4 Q T → ∃ L ≤ 1, Path4 Q L T Tri4.W := by
      intro T hT
      cases T with
      | W => exact ⟨0, by omega, Path4.refl _⟩
      | drop i => exact ⟨1, by omega, Path4.cons ⟨hT, hW, Or.inr ⟨rfl, i, rfl⟩⟩ (Path4.refl _)⟩
    have fromW : ∀ T, validTri4 Q T → ∃ L ≤ 1, Path4 Q L Tri4.W T := by
      intro T hT
      cases T with
      | W => exact ⟨0, by omega, Path4.refl _⟩
      | drop i => exact ⟨1, by omega, Path4.cons ⟨hW, hT, Or.inl ⟨rfl, i, rfl⟩⟩ (Path4.refl _)⟩
    obtain ⟨L1, hL1, p1⟩ := toW T₁ h1
    obtain ⟨L2, hL2, p2⟩ := fromW T₂ h2
    have trans : ∀ {a b x y z}, Path4 Q a x y → Path4 Q b y z → Path4 Q (a + b) x z := by
      intro a b x y z pa pb
      induction pa with
      | refl _ => simpa using pb
      | @cons k u v w hstep _ ih =>
        have : k + 1 + b = (k + b) + 1 := by omega
        rw [this]; exact Path4.cons hstep (ih pb)
    exact ⟨L1 + L2, by omega, trans p1 p2⟩
  · have h02 : inPosTri (Q.P 0) (Q.P 1) (Q.P 2) Q.p ∨ inPosTri (Q.P 2) (Q.P 3) (Q.P 0) Q.p := by
      rcases lt_or_gt_of_ne Q.diag02 with hlt | hgt
      · left; exact ⟨Q.edge0, Q.edge1, by rw [orient_anti]; linarith⟩
      · right; exact ⟨Q.edge2, Q.edge3, hgt⟩
    have h13 : inPosTri (Q.P 1) (Q.P 2) (Q.P 3) Q.p ∨ inPosTri (Q.P 3) (Q.P 0) (Q.P 1) Q.p := by
      rcases lt_or_gt_of_ne Q.diag13 with hlt | hgt
      · left; exact ⟨Q.edge1, Q.edge2, by rw [orient_anti]; linarith⟩
      · right; exact ⟨Q.edge3, Q.edge0, hgt⟩
    rcases h02 with h3 | h1 <;> rcases h13 with h0 | h2
    · exact ⟨3, 0, by decide, h3, h0, fun _ hp => drop_dist_ge_two Q 3 0 (by decide) hp⟩
    · exact ⟨3, 2, by decide, h3, h2, fun _ hp => drop_dist_ge_two Q 3 2 (by decide) hp⟩
    · exact ⟨1, 0, by decide, h1, h0, fun _ hp => drop_dist_ge_two Q 1 0 (by decide) hp⟩
    · exact ⟨1, 2, by decide, h1, h2, fun _ hp => drop_dist_ge_two Q 1 2 (by decide) hp⟩

def adj4 (i : Fin 4) (v w : Fin 4) : Prop :=
  (w.val = (v.val + 1) % 4) ∨ (v.val = (w.val + 1) % 4) ∨
    (v.val = (i.val + 1) % 4 ∧ w.val = (i.val + 3) % 4) ∨
    (v.val = (i.val + 3) % 4 ∧ w.val = (i.val + 1) % 4)

theorem base_case_m4_property_B (Q : ConvexQuadPuncture) :
    ∃ iA iB : Fin 4, iA ≠ iB ∧ validTri4 Q (Tri4.drop iA) ∧ validTri4 Q (Tri4.drop iB) ∧
      (∀ L, Path4 Q L (Tri4.drop iA) (Tri4.drop iB) → 2 ≤ L) ∧
      (∀ v : Fin 4, ∃ xA xB : Fin 4, adj4 iA v xA ∧ adj4 iB v xB ∧
        (inPosTri (Q.P v) (Q.P xA) (Q.P xB) Q.p ∨ inPosTri (Q.P v) (Q.P xB) (Q.P xA) Q.p)) := by
  have h02 : inPosTri (Q.P 0) (Q.P 1) (Q.P 2) Q.p ∨ inPosTri (Q.P 2) (Q.P 3) (Q.P 0) Q.p := by
    rcases lt_or_gt_of_ne Q.diag02 with hlt | hgt
    · left; exact ⟨Q.edge0, Q.edge1, by rw [orient_anti]; linarith⟩
    · right; exact ⟨Q.edge2, Q.edge3, hgt⟩
  have h13 : inPosTri (Q.P 1) (Q.P 2) (Q.P 3) Q.p ∨ inPosTri (Q.P 3) (Q.P 0) (Q.P 1) Q.p := by
    rcases lt_or_gt_of_ne Q.diag13 with hlt | hgt
    · left; exact ⟨Q.edge1, Q.edge2, by rw [orient_anti]; linarith⟩
    · right; exact ⟨Q.edge3, Q.edge0, hgt⟩
  have cyc : ∀ a b c : ℝ × ℝ, inPosTri a b c Q.p → inPosTri b c a Q.p := by
    intro a b c ⟨h1, h2, h3⟩; exact ⟨h2, h3, h1⟩
  rcases h02 with h3 | h1 <;> rcases h13 with h0 | h2
  · refine ⟨3, 0, by decide, h3, h0, fun _ hp => drop_dist_ge_two Q 3 0 (by decide) hp, fun v => ?_⟩
    fin_cases v
    · exact ⟨2, 1, by unfold adj4; decide, by unfold adj4; decide, Or.inr h3⟩
    · exact ⟨2, 3, by unfold adj4; decide, by unfold adj4; decide, Or.inl h0⟩
    · exact ⟨0, 1, by unfold adj4; decide, by unfold adj4; decide, Or.inl (cyc _ _ _ (cyc _ _ _ h3))⟩
    · exact ⟨2, 1, by unfold adj4; decide, by unfold adj4; decide, Or.inr (cyc _ _ _ (cyc _ _ _ h0))⟩
  · refine ⟨3, 2, by decide, h3, h2, fun _ hp => drop_dist_ge_two Q 3 2 (by decide) hp, fun v => ?_⟩
    fin_cases v
    · exact ⟨2, 1, by unfold adj4; decide, by unfold adj4; decide, Or.inr h3⟩
    · exact ⟨0, 3, by unfold adj4; decide, by unfold adj4; decide, Or.inr (cyc _ _ _ (cyc _ _ _ h2))⟩
    · exact ⟨0, 1, by unfold adj4; decide, by unfold adj4; decide, Or.inl (cyc _ _ _ (cyc _ _ _ h3))⟩
    · exact ⟨0, 1, by unfold adj4; decide, by unfold adj4; decide, Or.inl h2⟩
  · refine ⟨1, 0, by decide, h1, h0, fun _ hp => drop_dist_ge_two Q 1 0 (by decide) hp, fun v => ?_⟩
    fin_cases v
    · exact ⟨2, 3, by unfold adj4; decide, by unfold adj4; decide, Or.inl (cyc _ _ _ (cyc _ _ _ h1))⟩
    · exact ⟨2, 3, by unfold adj4; decide, by unfold adj4; decide, Or.inl h0⟩
    · exact ⟨0, 3, by unfold adj4; decide, by unfold adj4; decide, Or.inr h1⟩
    · exact ⟨2, 1, by unfold adj4; decide, by unfold adj4; decide, Or.inr (cyc _ _ _ (cyc _ _ _ h0))⟩
  · refine ⟨1, 2, by decide, h1, h2, fun _ hp => drop_dist_ge_two Q 1 2 (by decide) hp, fun v => ?_⟩
    fin_cases v
    · exact ⟨2, 3, by unfold adj4; decide, by unfold adj4; decide, Or.inl (cyc _ _ _ (cyc _ _ _ h1))⟩
    · exact ⟨0, 3, by unfold adj4; decide, by unfold adj4; decide, Or.inr (cyc _ _ _ (cyc _ _ _ h2))⟩
    · exact ⟨0, 3, by unfold adj4; decide, by unfold adj4; decide, Or.inr h1⟩
    · exact ⟨0, 1, by unfold adj4; decide, by unfold adj4; decide, Or.inl h2⟩

theorem collinear_m4_diameter_zero :
    let v0 : ℝ × ℝ := (1, 0)
    let v1 : ℝ × ℝ := (0, 1)
    let v2 : ℝ × ℝ := (-1, 0)
    let v3 : ℝ × ℝ := (0, -1)
    let p  : ℝ × ℝ := (0, 0)
    ¬ inPosTri v1 v2 v3 p ∧
    ¬ inPosTri v2 v3 v0 p ∧
    ¬ inPosTri v3 v0 v1 p ∧
    ¬ inPosTri v0 v1 v2 p := by
  dsimp only [inPosTri, orient]
  norm_num

end PuncturedFlip.BaseCase4
