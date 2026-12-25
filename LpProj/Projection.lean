module

public import LpProj.Compare
public import LpProj.Statement

@[expose] public section

/-!
# Orthogonal projections in coordinates
-/

open MeasureTheory Set Matrix Module Filter Topology
open scoped ENNReal

namespace LpProj

variable {κ m : Type*} [Fintype κ] [Fintype m]

/-! ### The unit balls -/

/-- The unit ball of `ℓ_p` in `m → ℝ`. -/
def B (p : ℝ≥0∞) (m : Type*) [Fintype m] : Set (m → ℝ) := {x | ‖WithLp.toLp p x‖ ≤ 1}

theorem B_real {q : ℝ} (hq : 0 < q) : B (ENNReal.ofReal q) m = {x | ∑ i, |x i| ^ q ≤ 1} := by
  ext x
  have h1 : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have h3 : 0 ≤ ∑ i, |x i| ^ q := by positivity
  have h4 := Real.rpow_le_rpow_iff h3 zero_le_one (show 0 < 1 / q by positivity)
  rw [Real.one_rpow] at h4
  rw [B, mem_ofPred_eq, PiLp.norm_eq_sum (by rw [h1]; exact hq), h1]
  simpa using h4

theorem B_top : B ∞ m = {x | ∀ i, |x i| ≤ 1} := by
  ext x
  rw [B, mem_ofPred_eq, PiLp.norm_eq_ciSup]
  constructor
  · intro h i
    exact (le_ciSup (f := fun i => ‖(WithLp.toLp ∞ x : PiLp ∞ fun _ : m => ℝ) i‖)
      (Set.finite_range _).bddAbove i).trans h
  · intro h
    exact Real.iSup_le (fun i => by simpa using h i) zero_le_one

theorem abs_le_of_sum {q : ℝ} (hq : 0 < q) {x : m → ℝ} (h : ∑ i, |x i| ^ q ≤ 1) (i : m) :
    |x i| ≤ 1 := by
  have h2 : |x i| ^ q ≤ 1 := (Finset.single_le_sum (f := fun i => |x i| ^ q)
    (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)).trans h
  by_contra h'
  exact absurd h2 (not_le.2 (Real.one_lt_rpow (not_le.1 h') hq))

theorem B_mono_real {r q : ℝ} (hr : 0 < r) (hrq : r ≤ q) :
    {x : m → ℝ | ∑ i, |x i| ^ r ≤ 1} ⊆ {x | ∑ i, |x i| ^ q ≤ 1} := fun x hx =>
  (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg _)
    (abs_le_of_sum hr hx i) hrq fun _ h => absurd h (hr.trans_le hrq).ne').trans hx

/-- The linear map `x ↦ ∑ x i • a i`. -/
def L (a : m → κ → ℝ) (x : m → ℝ) : κ → ℝ := ∑ i, x i • a i

theorem image_ball {q : ℝ} (hq : 0 < q) (a : m → κ → ℝ) :
    L a '' {x | ∑ i, |x i| ^ q ≤ 1} = lqBody q 1 (dbl a) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Sum.elim (fun i => max (x i) 0) fun i => max (-x i) 0, ?_, ?_, ?_⟩
    · rintro (i | i) <;> exact le_max_right _ _
    · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hx
      simp only [Sum.elim_inl, Sum.elim_inr]
      rcases le_total (x i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), Real.zero_rpow hq.ne', zero_add,
          abs_of_nonpos h]
      · rw [max_eq_left h, max_eq_right (by linarith), Real.zero_rpow hq.ne', add_zero,
          abs_of_nonneg h]
    · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Sum.elim_inl, Sum.elim_inr, dbl]
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
      congr 1
      rcases le_total (x i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rintro ⟨c, hc, hs, rfl⟩
    refine ⟨fun i => c (.inl i) - c (.inr i), ?_, ?_⟩
    · refine le_trans ?_ hs
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := hc (.inl i)
      have h2 := hc (.inr i)
      rcases le_total (c (.inl i)) (c (.inr i)) with h | h
      · calc |c (.inl i) - c (.inr i)| ^ q ≤ c (.inr i) ^ q := by
              refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq.le
              rw [abs_le]; constructor <;> linarith
          _ ≤ _ := le_add_of_nonneg_left (Real.rpow_nonneg h1 _)
      · calc |c (.inl i) - c (.inr i)| ^ q ≤ c (.inl i) ^ q := by
              refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq.le
              rw [abs_le]; constructor <;> linarith
          _ ≤ _ := le_add_of_nonneg_right (Real.rpow_nonneg h2 _)
    · simp only [L]
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [dbl, Sum.elim_inl, Sum.elim_inr]
      rw [smul_neg, sub_smul, sub_eq_add_neg]

/-! ### Volume on a subspace -/

variable (E : Submodule ℝ (Eu m))

/-- The coordinates of the projections of the standard basis vectors. -/
noncomputable def gen (i : m) (k : Fin (finrank ℝ E)) : ℝ := (stdOrthonormalBasis ℝ E k : Eu m) i

theorem volE_eq (S : Set E) :
    volE E S = volume ((stdOrthonormalBasis ℝ E).toBasis.equivFunL '' S) := by
  set b := (stdOrthonormalBasis ℝ E).toBasis
  have h1 := b.map_addHaar b.equivFunL
  have h2 : b.map b.equivFunL.toLinearEquiv = Pi.basisFun ℝ (Fin (finrank ℝ E)) := by
    refine Basis.eq_of_apply_eq fun k => ?_
    ext l
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [h2, Basis.addHaar_def (Pi.basisFun ℝ (Fin (finrank ℝ E))), Basis.parallelepiped_basisFun,
    addHaarMeasure_eq_volume_pi] at h1
  have h3 := b.equivFunL.toHomeomorph.toMeasurableEquiv.map_apply (μ := b.addHaar)
    (b.equivFunL '' S)
  rw [← h1]
  refine Eq.trans ?_ h3.symm
  change b.addHaar S = b.addHaar (b.equivFunL ⁻¹' (b.equivFunL '' S))
  rw [preimage_image_eq S b.equivFunL.injective]

theorem coord_proj (x : Eu m) :
    (stdOrthonormalBasis ℝ E).toBasis.equivFunL (E.orthogonalProjectionOnto x) =
      L (gen E) x := by
  ext k
  have h1 : (stdOrthonormalBasis ℝ E).toBasis.equivFunL (E.orthogonalProjectionOnto x) k =
      inner ℝ (stdOrthonormalBasis ℝ E k) (E.orthogonalProjectionOnto x) := by
    simp [OrthonormalBasis.repr_apply_apply]
  rw [h1, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, PiLp.inner_apply]
  simp [gen, L]

theorem projVol_eq (p : ℝ≥0∞) : projVol p E = volume (L (gen E) '' B p m) := by
  rw [projVol, volE_eq, image_image]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, (coord_proj E x).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨WithLp.toLp 2 x, hx, coord_proj E _⟩

theorem ballVol_eq (p : ℝ≥0∞) (n : ℕ) : ballVol p n = volume (B p (Fin n)) := by
  rw [ballVol, ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin n)).measure_preimage_equiv]
  rfl

theorem projVol_real {q : ℝ} (hq : 0 < q) :
    projVol (ENNReal.ofReal q) E = volume (lqBody q 1 (dbl (gen E))) := by
  rw [projVol_eq, B_real hq, image_ball hq]

theorem ballVol_real {q : ℝ} (hq : 1 ≤ q) (n : ℕ) :
    ballVol (ENNReal.ofReal q) n = ENNReal.ofReal (V q n) := by
  rw [ballVol_eq, B_real (by linarith), volume_ball hq, Fintype.card_fin]

theorem ballVol_top (n : ℕ) : ballVol ∞ n = ENNReal.ofReal (2 ^ n) := by
  have h : B ∞ (Fin n) = Icc (fun _ => -1) fun _ => 1 := by
    rw [B_top]; ext x; simp [abs_le, Pi.le_def, forall_and]
  rw [ballVol_eq, h, Real.volume_Icc_pi]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-! ### Coordinate subspaces -/

theorem sum_gen (u : Fin (finrank ℝ E) → ℝ) (i : m) :
    u ⬝ᵥ gen E i = (∑ k, u k • (stdOrthonormalBasis ℝ E k : Eu m)) i := by
  simp [gen, dotProduct]

theorem exists_det_gen : ∃ f, (rowM (gen E) f).det ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 := det_sum_vecMulVec (fun _ => (1 : ℝ)) (gen E)
  have h2 : ∑ i, (1 : ℝ) • vecMulVec (gen E i) (gen E i) = 1 := by
    ext k l
    have h3 := orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ E).orthonormal l k
    rw [Submodule.coe_inner, PiLp.inner_apply] at h3
    simp only [one_smul, Matrix.sum_apply, vecMulVec_apply, Matrix.one_apply]
    rw [show (if k = l then (1 : ℝ) else 0) = if l = k then 1 else 0 by simp [eq_comm], ← h3]
    simp [gen]
  have h4 : ∑ f : Fin (finrank ℝ E) → m, (Matrix.of fun k => gen E (f k)).det ^ 2 *
      ∏ _k : Fin (finrank ℝ E), (1 : ℝ) = 0 :=
    Finset.sum_eq_zero fun f _ => by
      rw [show (Matrix.of fun k => gen E (f k)).det = 0 from hcon f]; ring
  rw [h2, h4, det_one, mul_one] at h1
  exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _) h1

/-- The standard basis vector in the Euclidean space. -/
noncomputable def ee (i : m) : Eu m := WithLp.toLp 2 fun j => ({i} : Set m).indicator 1 j

theorem ee_apply [DecidableEq m] (i j : m) : ee i j = if j = i then 1 else 0 := by
  simp [ee, indicator_apply]

theorem coord_eq_zero {i : m} (h : gen E i = 0) {x : Eu m} (hx : x ∈ E) : x i = 0 := by
  have h2 := (stdOrthonormalBasis ℝ E).toBasis.sum_repr ⟨x, hx⟩
  have h3 := congrArg E.subtype h2
  rw [map_sum] at h3
  have h4 : x = ∑ k, ((stdOrthonormalBasis ℝ E).toBasis.repr ⟨x, hx⟩ k) •
      (stdOrthonormalBasis ℝ E k : Eu m) := by
    refine Eq.trans h3.symm (Finset.sum_congr rfl fun k _ => ?_)
    simp
  rw [h4, ← sum_gen, h, dotProduct_zero]

theorem isCoordinate_of_gen {f : Fin (finrank ℝ E) → m} (h : ∀ j, j ∉ range f → gen E j = 0) :
    IsCoordinate E := by
  classical
  have h1 : ∀ x : Eu m, (∀ i ∉ range f, x i = 0) → x ∈ Submodule.span ℝ (range (ee ∘ f)) := by
    intro x hx
    have h1 : x = ∑ i, x i • ee i := by
      ext j
      simp [ee_apply]
    rw [h1]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ range f
    · obtain ⟨k, rfl⟩ := hi
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [hx i hi, zero_smul]; exact Submodule.zero_mem _
  have h2 : ∀ x ∈ E, ∀ i ∉ range f, x i = 0 := fun x hx i hi => coord_eq_zero E (h i hi) hx
  have h3 : E = Submodule.span ℝ (range (ee ∘ f)) := by
    refine Submodule.eq_of_le_of_finrank_le (fun x hx => h1 x (h2 x hx)) ?_
    have := finrank_range_le_card (R := ℝ) (ee ∘ f)
    simpa [Set.finrank] using this
  exact ⟨range f, fun x => ⟨h2 x, fun hx => by rw [h3]; exact h1 x hx⟩⟩

theorem exists_extra (h : ¬IsCoordinate E) :
    ∃ f : Fin (finrank ℝ E) → m, (rowM (gen E) f).det ≠ 0 ∧ ∃ j, j ∉ range f ∧ gen E j ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_det_gen E
  refine ⟨f, hf, ?_⟩
  by_contra hcon
  push Not at hcon
  exact h (isCoordinate_of_gen E hcon)

theorem gen_dot {i j : m} (hi : ee i ∈ E) (hj : ee j ∈ E) :
    gen E i ⬝ᵥ gen E j = ee i j := by
  classical
  have h := (stdOrthonormalBasis ℝ E).sum_inner_mul_inner ⟨ee i, hi⟩ ⟨ee j, hj⟩
  simp only [Submodule.coe_inner, PiLp.inner_apply, ee_apply] at h
  rw [ee_apply]
  simp only [dotProduct, gen]
  simpa [eq_comm] using h

theorem projVol_of_isCoordinate (h : IsCoordinate E) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    projVol p E = ballVol p (finrank ℝ E) := by
  classical
  obtain ⟨s, hs⟩ := h
  obtain ⟨f, hf⟩ := exists_det_gen E
  have hinj := inj_of_det hf
  have hE : ∀ i ∈ s, ee i ∈ E := fun i hi => (hs _).2 fun j hj => by
    rw [ee_apply, ite_eq_right (fun h : j = i => hj (h ▸ hi))]
  have hz : ∀ i ∉ s, gen E i = 0 := fun i hi =>
    funext fun k => (hs _).1 (stdOrthonormalBasis ℝ E k).2 i hi
  have hfs : ∀ k, f k ∈ s := by
    intro k
    by_contra hk
    exact hf (Matrix.det_eq_zero_of_row_eq_zero k fun l => by simp [rowM, hz _ hk])
  have hAA : rowM (gen E) f * (rowM (gen E) f)ᵀ = 1 := by
    ext k l
    have h1 := gen_dot E (hE _ (hfs k)) (hE _ (hfs l))
    rw [ee_apply] at h1
    rw [Matrix.mul_apply', Matrix.one_apply]
    refine Eq.trans h1 ?_
    simp [hinj.eq_iff, eq_comm]
  have hdet : |(rowM (gen E) f).det| = 1 := by
    have h1 := congrArg Matrix.det hAA
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    rcases mul_self_eq_one_iff.1 h1 with h | h <;> simp [h]
  -- every index with a nonzero projection is in the range of `f`
  have hrange : ∀ j, j ∉ range f → gen E j = 0 := by
    intro j hj
    by_cases hjs : j ∈ s
    · have h1 : rowM (gen E) f *ᵥ gen E j = 0 := by
        ext k
        have h2 := gen_dot E (hE _ (hfs k)) (hE _ hjs)
        rw [ee_apply, ite_eq_right (fun h => hj ⟨k, h.symm⟩)] at h2
        exact h2
      exact Matrix.eq_zero_of_mulVec_eq_zero hf h1
    · exact hz j hjs
  have hL : ∀ x : m → ℝ, L (gen E) x = Matrix.toLin' (rowM (gen E) f)ᵀ (x ∘ f) := by
    intro x
    ext l
    rw [L, Finset.sum_apply, sum_split hinj, Finset.sum_eq_zero (s := (Finset.univ.image f)ᶜ),
      add_zero, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    · exact Finset.sum_congr rfl fun k _ => by simp [rowM, mul_comm]
    · intro i hi
      rw [hrange i (by simpa using hi)]; simp
  -- restriction and extension by zero
  let g : (Fin (finrank ℝ E) → ℝ) → m → ℝ := fun y => Function.extend f y 0
  have hg : ∀ y, g y ∘ f = y := fun y => funext fun k => hinj.extend_apply _ _ _
  have hB : (fun x : m → ℝ => x ∘ f) '' B p m = B p (Fin (finrank ℝ E)) := by
    have key : ∀ q : ℝ, ∀ x : m → ℝ, ∑ i, |x i| ^ q =
        ∑ k, |x (f k)| ^ q + ∑ i ∈ (Finset.univ.image f)ᶜ, |x i| ^ q :=
      fun q x => sum_split hinj fun i => |x i| ^ q
    have hout : ∀ y, ∀ i ∉ range f, g y i = 0 := fun y i hi =>
      Function.extend_apply' _ _ _ (by simpa using hi)
    rcases eq_or_ne p ∞ with rfl | hpt
    · rw [B_top, B_top]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩ k; exact hx _
      · intro hy
        refine ⟨g y, fun i => ?_, hg y⟩
        by_cases hi : i ∈ range f
        · obtain ⟨k, rfl⟩ := hi
          rw [show g y (f k) = y k from congrFun (hg y) k]; exact hy k
        · rw [hout y i hi]; simp
    · have hq : 1 ≤ p.toReal := by
        rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
      rw [← ENNReal.ofReal_toReal hpt, B_real (by linarith), B_real (by linarith)]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [mem_ofPred_eq] at hx ⊢
        refine le_trans ?_ hx
        rw [key]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)
      · intro hy
        rw [mem_ofPred_eq] at hy
        refine ⟨g y, ?_, hg y⟩
        rw [mem_ofPred_eq, key, Finset.sum_eq_zero (s := (Finset.univ.image f)ᶜ), add_zero]
        · have : ∀ k, g y (f k) = y k := fun k => congrFun (hg y) k
          simpa only [this] using hy
        · intro i hi
          rw [hout y i (by simpa using hi), abs_zero, Real.zero_rpow (by linarith)]
  have himg : L (gen E) '' B p m =
      Matrix.toLin' (rowM (gen E) f)ᵀ '' B p (Fin (finrank ℝ E)) := by
    rw [← hB, image_image]
    exact image_congr fun x _ => hL x
  rw [projVol_eq, ballVol_eq, himg, Measure.addHaar_image_linearMap, LinearMap.det_toLin',
    Matrix.det_transpose, hdet]
  simp

/-- For `p = 2` the projection is a Euclidean ball. -/
theorem projVol_two : projVol 2 E = ballVol 2 (finrank ℝ E) := by
  rw [projVol_eq, ballVol_eq]
  congr 1
  have hr : ∀ e : E, WithLp.toLp 2 ((stdOrthonormalBasis ℝ E).toBasis.equivFunL e) =
      (stdOrthonormalBasis ℝ E).repr e := by
    intro e; ext k; simp
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 := coord_proj E (WithLp.toLp 2 x)
    change L (gen E) (WithLp.toLp 2 x : Eu m) ∈ _
    rw [← h1]
    change ‖WithLp.toLp 2 _‖ ≤ 1
    rw [hr, LinearIsometryEquiv.norm_map]
    exact (E.norm_orthogonalProjectionOnto_apply_le _).trans hx
  · intro hy
    let e : E := (stdOrthonormalBasis ℝ E).repr.symm (WithLp.toLp 2 y)
    have he : ‖e‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact hy
    refine ⟨(e : Eu m), he, ?_⟩
    rw [← coord_proj, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    have := hr e
    rw [LinearIsometryEquiv.apply_symm_apply] at this
    exact congrArg WithLp.ofLp this

end LpProj
