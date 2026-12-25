module

public import Mathlib

@[expose] public section

/-!
# Definitions used in the main statements
-/

open MeasureTheory Set Module
open scoped ENNReal

namespace LpProj

variable {m : Type*} [Fintype m]

/-- The Euclidean space with coordinates indexed by `m`. -/
abbrev Eu (m : Type*) := EuclideanSpace ℝ m

/-- Lebesgue measure on a subspace, normalised by an orthonormal basis. -/
noncomputable def volE (E : Submodule ℝ (Eu m)) : Measure E :=
  (stdOrthonormalBasis ℝ E).toBasis.addHaar

/-- The unit ball of `ℓ_p` in the coordinates indexed by `m`, as a subset of Euclidean space. -/
def lpBall (p : ℝ≥0∞) (m : Type*) [Fintype m] : Set (Eu m) :=
  {x | ‖WithLp.toLp p (WithLp.ofLp x)‖ ≤ 1}

/-- `E` is a coordinate subspace: for some set `s` of coordinates it consists of all vectors
vanishing outside `s`. Equivalently, `E` is spanned by standard basis vectors. -/
def IsCoordinate (E : Submodule ℝ (Eu m)) : Prop :=
  ∃ s : Set m, ∀ x : Eu m, x ∈ E ↔ ∀ i ∉ s, x i = 0

/-- The volume of the orthogonal projection of the unit ball of `ℓ_p` onto `E`. -/
noncomputable def projVol (p : ℝ≥0∞) (E : Submodule ℝ (Eu m)) : ℝ≥0∞ :=
  volE E (E.orthogonalProjectionOnto '' lpBall p m)

/-- The volume of the unit ball of `ℓ_p` in dimension `n`. -/
noncomputable def ballVol (p : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := volume (lpBall p (Fin n))

end LpProj
