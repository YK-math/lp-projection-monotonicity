module

public import Mathlib

@[expose] public section

/-!
# Volumes of projections of `ℓ_p` balls

Let `E` be a subspace of `n`-dimensional Euclidean space, and let `k` be its dimension. The volume of the
orthogonal projection of the unit ball of `ℓ_p` onto `E`, divided by the volume of the unit ball of
`ℓ_p` in dimension `k`, is studied as a function of `p ∈ [1, ∞]`. The main statements are

* `LpProj.projection_ratio_strictMonoOn`: it is strictly increasing unless `E` is a coordinate subspace;
* `LpProj.projection_ratio_eq_one`: it is constant if `E` is a coordinate subspace.

Consequences for `p ≤ 2` and `p ≥ 2` are `LpProj.projection_le`, `LpProj.projection_ge` and
`LpProj.projection_eq_iff`.

The coordinates are indexed by a finite type `m`. Exponents and volumes take values in `[0, ∞]`.
-/

open MeasureTheory Set Module
open scoped ENNReal

namespace LpProj

section Definitions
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

end Definitions

/-- Unless `E` is a coordinate subspace, the volume of the projection of the unit ball of `ℓ_p` onto
`E`, divided by the volume of the unit ball of `ℓ_p` of the same dimension, is strictly increasing in
`p ∈ [1, ∞]`. -/
theorem projection_ratio_strictMonoOn {m : Type*} [Fintype m] (E : Submodule ℝ (Eu m))
    (hE : ¬IsCoordinate E) :
    StrictMonoOn (fun p => projVol p E / ballVol p (finrank ℝ E)) (Ici 1) := by
  sorry

/-- If `E` is a coordinate subspace, the ratio is equal to one for every `p`. -/
theorem projection_ratio_eq_one {m : Type*} [Fintype m] (E : Submodule ℝ (Eu m))
    (hE : IsCoordinate E) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    projVol p E / ballVol p (finrank ℝ E) = 1 := by
  sorry

/-- For `1 ≤ p ≤ 2` the projection has at most the volume of the unit ball of the same dimension. -/
theorem projection_le {m : Type*} [Fintype m] (E : Submodule ℝ (Eu m)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp2 : p ≤ 2) : projVol p E ≤ ballVol p (finrank ℝ E) := by
  sorry

/-- For `2 ≤ p ≤ ∞` the projection has at least the volume of the unit ball of the same dimension. -/
theorem projection_ge {m : Type*} [Fintype m] (E : Submodule ℝ (Eu m)) {p : ℝ≥0∞} (hp : 2 ≤ p) :
    ballVol p (finrank ℝ E) ≤ projVol p E := by
  sorry

/-- For `p ≠ 2` equality holds in the last two statements exactly for coordinate subspaces. -/
theorem projection_eq_iff {m : Type*} [Fintype m] (E : Submodule ℝ (Eu m)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp2 : p ≠ 2) : projVol p E = ballVol p (finrank ℝ E) ↔ IsCoordinate E := by
  sorry

/-- The volumes of the unit balls are positive and finite, so that the ratios above are meaningful. -/
theorem ballVol_ne_zero_ne_top {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) :
    ballVol p n ≠ 0 ∧ ballVol p n ≠ ∞ := by
  sorry

end LpProj
