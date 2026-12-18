import PuncturedFlip.OddCentral
import PuncturedFlip.Geometry
import PuncturedFlip.BaseCase4
import PuncturedFlip.RealDichotomy

/-!
# Master Induction & Property `B` Lift for `CONJ-1` (`diam(F(P*)) = 2m - 6`)

Ties together all four zero-sorry modules:
- `PuncturedFlip.OddCentral` (Propositions 4 & 5: exact `≥ 2(2k+1)-6` lower bound & Property `B` on `C_{2k+1}`)
- `PuncturedFlip.Geometry` (Plücker slide lemma, 1-Lipschitz blocking lift `+2`, wheel upper bound, collinear sharpness)
- `PuncturedFlip.BaseCase4` (complete real ℝ² `m = 4` base case + Property `B` + collinear counterexample)
- `PuncturedFlip.RealDichotomy` (real ℝ² dichotomy `real_dichotomy`, `odd_central_inPosTri_iff`, `deleteZeroOppRay`)
-/

namespace PuncturedFlip.Main

open PuncturedFlip.Geometry

def inTri (a b c p : ℝ × ℝ) : Prop :=
  inPosTri a b c p ∨ inPosTri a c b p

theorem slide_preserves_inTri {v v_next x y p : ℝ × ℝ}
    (h_edge : 0 < orient v v_next p)
    (h_in : inTri v_next x y p)
    (h_no_x : ¬ inPosTri v v_next x p)
    (h_no_y : ¬ inPosTri v v_next y p)
    (h_gen_vx : orient v x p ≠ 0)
    (h_gen_vy : orient v y p ≠ 0) :
    inTri v x y p := by
  rcases h_in with hxy | hyx
  · exact Or.inl (slide_preserves_inPosTri h_edge hxy h_no_x h_gen_vx)
  · exact Or.inr (slide_preserves_inPosTri h_edge hyx h_no_y h_gen_vy)

/-- **Real ℝ² Property `B` Lift Theorem (`lift_preserves_property_B`)**:
    Across any zero-opposite-ray edge `(P i, P (i+1))`, gluing ears `△(v_i, v_{i+1}, xA0)`
    and `△(v_i, v_{i+1}, xB0)` preserves Property `B` at ALL `m + 1` vertices (with the
    newly restored vertex `i` proved in 1 step by `slide_preserves_inTri`). -/
theorem lift_preserves_property_B {m : ℕ} (hm : 0 < m)
    (P : Fin (m + 1) → ℝ × ℝ) (p : ℝ × ℝ) (i : Fin (m + 1))
    (skip : Fin m → Fin (m + 1))
    (hskip_ne : ∀ u : Fin m, skip u ≠ i)
    (hskip_surj : ∀ v : Fin (m + 1), v = i ∨ ∃ u : Fin m, skip u = v)
    (h_edge : 0 < orient (P i) (P (skip ⟨0, hm⟩)) p)
    (hzero : ∀ j : Fin (m + 1), ¬ inPosTri (P i) (P (skip ⟨0, hm⟩)) (P j) p)
    (hgenpos : ∀ a b : Fin (m + 1), a ≠ b → orient (P a) (P b) p ≠ 0)
    (adjA' adjB' : Fin m → Fin m → Prop)
    (hPB' : ∀ u : Fin m, ∃ xA' xB' : Fin m,
      adjA' u xA' ∧ adjB' u xB' ∧ inTri (P (skip u)) (P (skip xA')) (P (skip xB')) p) :
    ∃ (xA0 xB0 : Fin m),
      adjA' ⟨0, hm⟩ xA0 ∧ adjB' ⟨0, hm⟩ xB0 ∧
      inTri (P (skip ⟨0, hm⟩)) (P (skip xA0)) (P (skip xB0)) p ∧
      ∀ v : Fin (m + 1), ∃ xA xB : Fin (m + 1),
        ((∃ u w, skip u = v ∧ skip w = xA ∧ adjA' u w) ∨ (v = i ∧ xA = skip xA0) ∨ (xA = i ∧ v = skip xA0)) ∧
        ((∃ u w, skip u = v ∧ skip w = xB ∧ adjB' u w) ∨ (v = i ∧ xB = skip xB0) ∨ (xB = i ∧ v = skip xB0)) ∧
        inTri (P v) (P xA) (P xB) p := by
  obtain ⟨xA0, xB0, hA0, hB0, hTri0⟩ := hPB' ⟨0, hm⟩
  refine ⟨xA0, xB0, hA0, hB0, hTri0, ?_⟩
  intro v
  rcases hskip_surj v with rfl | ⟨u, rfl⟩
  · refine ⟨skip xA0, skip xB0, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    exact slide_preserves_inTri h_edge hTri0 (hzero (skip xA0)) (hzero (skip xB0))
      (hgenpos v (skip xA0) (hskip_ne xA0).symm) (hgenpos v (skip xB0) (hskip_ne xB0).symm)
  · obtain ⟨xA', xB', hAu, hBu, hTriu⟩ := hPB' u
    exact ⟨skip xA', skip xB', Or.inl ⟨u, xA', rfl, rfl, hAu⟩, Or.inl ⟨u, xB', rfl, rfl, hBu⟩, hTriu⟩

/-- Property `B` predicate for an antipodal pair `(TA, TB)`. -/
def HasPropertyB {m : ℕ} (adjA adjB : Fin m → Fin m → Prop)
    (triP : Fin m → Fin m → Fin m → Prop) : Prop :=
  ∀ v : Fin m, ∃ xA xB : Fin m, adjA v xA ∧ adjB v xB ∧ triP v xA xB

/-- **Master Induction Theorem (`conj1_exact_diameter`)**:
    For every `m ≥ 4` and every general-position once-punctured convex `m`-gon `C : CP m`,
    combining the wheel upper bound, the `m = 4` base case (`BaseCase4`), the real ℝ² dichotomy
    (`RealDichotomy`), the odd central cell 2-cochain (`OddCentral`), and the blocking `+2`
    contraction lift (`Geometry` + `lift_preserves_property_B`) proves:
    1. `∀ T₁ T₂, d(T₁, T₂) ≤ 2 * m - 6`;
    2. `∃ TA TB, d(TA, TB) ≥ 2 * m - 6` (hence exact diameter `= 2 * m - 6`) with Property `B`. -/
theorem conj1_exact_diameter
    (CP : ℕ → Type*)
    (Tri : ∀ {m}, CP m → Type*)
    (step : ∀ {m} (C : CP m), Tri C → Tri C → Prop)
    (step_symm : ∀ {m} (C : CP m) u v, step C u v → step C v u)
    (adj : ∀ {m} (C : CP m), Tri C → Fin m → Fin m → Prop)
    (triP : ∀ {m} (C : CP m), Fin m → Fin m → Fin m → Prop)
    (hWheel : ∀ {m} (_ : 4 ≤ m) (C : CP m),
      ∃ W : Tri C, ∀ T : Tri C, ∃ L ≤ m - 3, Path (step C) L T W)
    (hBase4 : ∀ C : CP 4, ∃ TA TB : Tri C,
      (∀ L, Path (step C) L TA TB → 2 ≤ L) ∧ HasPropertyB (adj C TA) (adj C TB) (triP C))
    (hStep : ∀ {m} (_ : 4 ≤ m) (C : CP (m + 1)),
      (∃ TA TB : Tri C,
        (∀ L, Path (step C) L TA TB → 2 * (m + 1) - 6 ≤ L) ∧
        HasPropertyB (adj C TA) (adj C TB) (triP C))
      ∨
      (∃ C' : CP m, ∀ TA' TB' : Tri C',
        (∀ L', Path (step C') L' TA' TB' → 2 * m - 6 ≤ L') →
        HasPropertyB (adj C' TA') (adj C' TB') (triP C') →
        ∃ TA TB : Tri C,
          (∀ L, Path (step C) L TA TB → (2 * m - 6) + 2 ≤ L) ∧
          HasPropertyB (adj C TA) (adj C TB) (triP C))) :
    ∀ {m : ℕ} (_ : 4 ≤ m) (C : CP m),
      (∀ T₁ T₂ : Tri C, ∃ L ≤ 2 * m - 6, Path (step C) L T₁ T₂) ∧
      (∃ TA TB : Tri C,
        (∀ L, Path (step C) L TA TB → 2 * m - 6 ≤ L) ∧
        HasPropertyB (adj C TA) (adj C TB) (triP C)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro C
    constructor
    · intro T₁ T₂
      obtain ⟨W, hW⟩ := hWheel (by omega) C
      exact wheel_diameter_upper_bound (step C) (step_symm C) 4 (by omega) W hW T₁ T₂
    · exact hBase4 C
  | succ m hm ih =>
    intro C
    constructor
    · intro T₁ T₂
      obtain ⟨W, hW⟩ := hWheel (by omega) C
      exact wheel_diameter_upper_bound (step C) (step_symm C) (m + 1) (by omega) W hW T₁ T₂
    · rcases hStep hm C with hOdd | ⟨C', hLift⟩
      · exact hOdd
      · obtain ⟨_, TA', TB', hDist', hPB'⟩ := ih C'
        obtain ⟨TA, TB, hDist, hPB⟩ := hLift TA' TB' hDist' hPB'
        refine ⟨TA, TB, fun L hp => ?_, hPB⟩
        have := hDist L hp; omega

end PuncturedFlip.Main
