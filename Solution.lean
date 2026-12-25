module

public import LpProj

public section

/-!
# Proofs of the statements in `Challenge.lean`

The definitions and the full development are in `LpProj`.
-/

open MeasureTheory Set Module
open scoped ENNReal

namespace LpProj

theorem projection_ratio_strictMonoOn {m : Type*} [Fintype m] (E : Submodule ℝ (Eu m))
    (hE : ¬IsCoordinate E) :
    StrictMonoOn (fun p => projVol p E / ballVol p (finrank ℝ E)) (Ici 1) := by
  exact ratio_strictMonoOn E hE

theorem projection_ratio_eq_one {m : Type*} [Fintype m] (E : Submodule ℝ (Eu m))
    (hE : IsCoordinate E) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    projVol p E / ballVol p (finrank ℝ E) = 1 := by
  exact ratio_eq_one E hE hp

theorem projection_le {m : Type*} [Fintype m] (E : Submodule ℝ (Eu m)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp2 : p ≤ 2) : projVol p E ≤ ballVol p (finrank ℝ E) := by
  exact projVol_le E hp hp2

theorem projection_ge {m : Type*} [Fintype m] (E : Submodule ℝ (Eu m)) {p : ℝ≥0∞} (hp : 2 ≤ p) :
    ballVol p (finrank ℝ E) ≤ projVol p E := by
  exact le_projVol E hp

theorem projection_eq_iff {m : Type*} [Fintype m] (E : Submodule ℝ (Eu m)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp2 : p ≠ 2) : projVol p E = ballVol p (finrank ℝ E) ↔ IsCoordinate E := by
  exact projVol_eq_iff E hp hp2

theorem ballVol_ne_zero_ne_top {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) :
    ballVol p n ≠ 0 ∧ ballVol p n ≠ ∞ := by
  exact ballVol_ne hp n

end LpProj
