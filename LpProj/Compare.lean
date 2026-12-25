module

public import LpProj.Transport

@[expose] public section

/-!
# Comparison of two exponents

The integrands in the formula for the exponent `r` and in the lower bound for the exponent `q` are
compared pointwise, by the Cauchy--Binet formula.
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal

namespace LpProj

variable {κ m : Type*} [Fintype κ] [Fintype m]

/-- The vectors `a i` together with their negatives. -/
def dbl (a : m → κ → ℝ) : m ⊕ m → κ → ℝ := Sum.elim a fun i => -a i

/-- The matrix with rows `b (f k)`. -/
def rowM {ι : Type*} (b : ι → κ → ℝ) (f : κ → ι) : Matrix κ κ ℝ := Matrix.of fun k => b (f k)

theorem inj_of_det [DecidableEq κ] {ι : Type*} {b : ι → κ → ℝ} {f : κ → ι}
    (hf : (rowM b f).det ≠ 0) : Function.Injective f := by
  intro k l h
  by_contra hkl
  exact hf (Matrix.det_zero_of_row_eq hkl (by ext l; simp [rowM, h]))

/-! ### One coordinate -/

/-- Symmetrised data for the exponent `r`. -/
noncomputable def c0 (p s : ℝ) : ℝ := max s 0 ^ p + max (-s) 0 ^ p
noncomputable def w0 (p s : ℝ) : ℝ := wt p s + wt p (-s)
/-- Symmetrised data for the exponent `q`. -/
noncomputable def c1 (r q p s : ℝ) : ℝ := cf r q p s ^ q + cf r q p (-s) ^ q
noncomputable def w1 (r q p s : ℝ) : ℝ := tw r q p s + tw r q p (-s)

variable {r q p : ℝ}

theorem c0_neg (p s : ℝ) : c0 p (-s) = c0 p s := by rw [c0, c0, neg_neg, add_comm]
theorem w0_neg (p s : ℝ) : w0 p (-s) = w0 p s := by rw [w0, w0, neg_neg, add_comm]
theorem c1_neg (r q p s : ℝ) : c1 r q p (-s) = c1 r q p s := by rw [c1, c1, neg_neg, add_comm]
theorem w1_neg (r q p s : ℝ) : w1 r q p (-s) = w1 r q p s := by rw [w1, w1, neg_neg, add_comm]

theorem cf_nonpos (hr : 1 ≤ r) (hq : 1 ≤ q) (hp : 1 < p) {s : ℝ} (hs : s ≤ 0) :
    cf r q p s = 0 := by
  rw [cf, max_eq_right hs, Real.zero_rpow (by linarith), T_zero hr hq]

theorem c0_pos_eq (hp : 1 < p) {s : ℝ} (hs : 0 < s) : c0 p s = s ^ p := by
  rw [c0, max_eq_left hs.le, max_eq_right (by linarith), Real.zero_rpow (by linarith), add_zero]

theorem c1_pos_eq (hr : 1 ≤ r) (hq : 1 ≤ q) (hp : 1 < p) {s : ℝ} (hs : 0 < s) :
    c1 r q p s = T r q (s ^ (p - 1)) ^ q := by
  rw [c1, cf_nonpos hr hq hp (show -s ≤ 0 by linarith), Real.zero_rpow (by linarith), add_zero, cf,
    max_eq_left hs.le]

theorem pow_conj (hpr : p.HolderConjugate r) {s : ℝ} (hs : 0 < s) : (s ^ (p - 1)) ^ r = s ^ p := by
  rw [← Real.rpow_mul hs.le, hpr.sub_one_mul_conj]

theorem c1_lt (hpr : p.HolderConjugate r) (hrq : r < q) {s : ℝ} (hs : s ≠ 0) :
    c1 r q p s < c0 p s := by
  have hr := hpr.symm.lt.le
  wlog h : 0 < s generalizing s
  · have := this (s := -s) (neg_ne_zero.2 hs)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hs))
    rwa [c1_neg, c0_neg] at this
  rw [c0_pos_eq hpr.lt h, c1_pos_eq hr (by linarith) hpr.lt h, ← pow_conj hpr h]
  exact T_rpow_lt hr hrq (Real.rpow_pos_of_pos h _)

theorem c_zero (hpr : p.HolderConjugate r) (hrq : r < q) : c1 r q p 0 = c0 p 0 := by
  have hr := hpr.symm.lt.le
  have := hpr.lt
  rw [c1, c0, neg_zero, cf_nonpos hr (by linarith) hpr.lt le_rfl, max_self,
    Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]

theorem c1_le (hpr : p.HolderConjugate r) (hrq : r < q) (s : ℝ) : c1 r q p s ≤ c0 p s := by
  rcases eq_or_ne s 0 with rfl | h
  · exact (c_zero hpr hrq).le
  · exact (c1_lt hpr hrq h).le

theorem w0_nonneg (hp : 1 < p) (s : ℝ) : 0 ≤ w0 p s :=
  add_nonneg (wt_nonneg hp _) (wt_nonneg hp _)

theorem w0_pos (hp : 1 < p) {s : ℝ} (hs : s ≠ 0) : 0 < w0 p s := by
  have h : ∀ t : ℝ, 0 < t → 0 < wt p t := fun t ht => by
    rw [wt, ite_eq_left ht]; exact mul_pos (by linarith) (Real.rpow_pos_of_pos ht _)
  rcases lt_or_gt_of_ne hs with h' | h'
  · exact add_pos_of_nonneg_of_pos (wt_nonneg hp _) (h _ (by linarith))
  · exact add_pos_of_pos_of_nonneg (h _ h') (wt_nonneg hp _)

theorem w1_eq (hpr : p.HolderConjugate r) (hrq : r < q) (s : ℝ) :
    w1 r q p s * Real.exp (-c1 r q p s) = C q / C r * (w0 p s * Real.exp (-c0 p s)) := by
  have hr := hpr.symm.lt.le
  have hq : 1 ≤ q := by linarith
  wlog h : 0 < s generalizing s
  · rcases (not_lt.1 h).eq_or_lt with rfl | h'
    · simp [w1, w0, tw, wt]
    · have := this (-s) (by linarith)
      rwa [w1_neg, c1_neg, w0_neg, c0_neg] at this
  have hs : 0 < s ^ (p - 1) := Real.rpow_pos_of_pos h _
  have e1 : wt p (-s) = 0 := by rw [wt, ite_eq_right (by linarith)]
  rw [c0_pos_eq hpr.lt h, c1_pos_eq hr hq hpr.lt h, w1, w0, tw, tw, e1, mul_zero, add_zero,
    add_zero, max_eq_left h.le, T', abs_of_pos hs, abs_of_pos (T_pos hr hq hs), pow_conj hpr h,
    Real.exp_neg (T r q (s ^ (p - 1)) ^ q)]
  field_simp

/-! ### All coordinates -/

theorem hp_dbl (a : m → κ → ℝ) (u : κ → ℝ) : hp p (dbl a) u = ∑ i, c0 p (u ⬝ᵥ a i) := by
  simp [hp, dbl, c0, Finset.sum_add_distrib]

theorem cost_dbl (a : m → κ → ℝ) (u : κ → ℝ) :
    cost r q p (dbl a) u = ∑ i, c1 r q p (u ⬝ᵥ a i) := by
  simp [cost, dbl, c1, Finset.sum_add_distrib]

theorem hess_dbl (a : m → κ → ℝ) (u : κ → ℝ) :
    hess p (dbl a) u = ∑ i, w0 p (u ⬝ᵥ a i) • vecMulVec (a i) (a i) := by
  simp [hess, dbl, w0, Finset.sum_add_distrib, add_smul, neg_vecMulVec, vecMulVec_neg]

theorem tmat_dbl (a : m → κ → ℝ) (u : κ → ℝ) :
    tmat r q p (dbl a) u = ∑ i, w1 r q p (u ⬝ᵥ a i) • vecMulVec (a i) (a i) := by
  simp [tmat, dbl, w1, Finset.sum_add_distrib, add_smul, neg_vecMulVec, vecMulVec_neg]

theorem sum_split [DecidableEq m] {f : κ → m} (hf : Function.Injective f) (g : m → ℝ) :
    ∑ i, g i = ∑ k, g (f k) + ∑ i ∈ (Finset.univ.image f)ᶜ, g i := by
  rw [← Finset.sum_add_sum_compl (Finset.univ.image f) g, Finset.sum_image fun _ _ _ _ h => hf h]

theorem term_eq [DecidableEq m] {f : κ → m} (hf : Function.Injective f) (w c : m → ℝ) :
    Real.exp (-∑ i, c i) * ∏ k, w (f k) =
      (∏ k, w (f k) * Real.exp (-c (f k))) * Real.exp (-∑ i ∈ (Finset.univ.image f)ᶜ, c i) := by
  rw [sum_split hf, neg_add, Real.exp_add, Finset.prod_mul_distrib, ← Real.exp_sum,
    Finset.sum_neg_distrib]
  ring

theorem prod_eq (hpr : p.HolderConjugate r) (hrq : r < q) (s : κ → ℝ) :
    ∏ k, w1 r q p (s k) * Real.exp (-c1 r q p (s k)) =
      (C q / C r) ^ Fintype.card κ * ∏ k, w0 p (s k) * Real.exp (-c0 p (s k)) := by
  simp_rw [w1_eq hpr hrq]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem ratio_pos (hpr : p.HolderConjugate r) (hrq : r < q) : 0 < C q / C r := by
  have := hpr.symm.lt
  exact div_pos (C_pos (by linarith)) (C_pos (by linarith))

theorem term_le [DecidableEq m] (hpr : p.HolderConjugate r) (hrq : r < q) {f : κ → m}
    (hf : Function.Injective f) (s : m → ℝ) :
    (C q / C r) ^ Fintype.card κ * (Real.exp (-∑ i, c0 p (s i)) * ∏ k, w0 p (s (f k))) ≤
      Real.exp (-∑ i, c1 r q p (s i)) * ∏ k, w1 r q p (s (f k)) := by
  rw [term_eq hf (fun i => w0 p (s i)) fun i => c0 p (s i),
    term_eq hf (fun i => w1 r q p (s i)) fun i => c1 r q p (s i),
    prod_eq hpr hrq fun k => s (f k), ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg (ratio_pos hpr hrq).le _)
    (Finset.prod_nonneg fun k _ => mul_nonneg (w0_nonneg hpr.lt _) (Real.exp_pos _).le))
  exact Real.exp_le_exp.2 (neg_le_neg (Finset.sum_le_sum fun i _ => c1_le hpr hrq _))

theorem term_lt [DecidableEq m] (hpr : p.HolderConjugate r) (hrq : r < q) {f : κ → m}
    (hf : Function.Injective f) {s : m → ℝ} (hs : ∀ k, s (f k) ≠ 0) {j : m} (hj : j ∉ range f)
    (hsj : s j ≠ 0) :
    (C q / C r) ^ Fintype.card κ * (Real.exp (-∑ i, c0 p (s i)) * ∏ k, w0 p (s (f k))) <
      Real.exp (-∑ i, c1 r q p (s i)) * ∏ k, w1 r q p (s (f k)) := by
  rw [term_eq hf (fun i => w0 p (s i)) fun i => c0 p (s i),
    term_eq hf (fun i => w1 r q p (s i)) fun i => c1 r q p (s i),
    prod_eq hpr hrq fun k => s (f k), ← mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos (pow_pos (ratio_pos hpr hrq) _)
    (Finset.prod_pos fun k _ => mul_pos (w0_pos hpr.lt (hs k)) (Real.exp_pos _)))
  refine Real.exp_lt_exp.2 (neg_lt_neg (Finset.sum_lt_sum (fun i _ => c1_le hpr hrq _) ⟨j, ?_,
    c1_lt hpr hrq hsj⟩))
  simpa using hj

theorem expand [DecidableEq κ] [DecidableEq m] (a : m → κ → ℝ) (w : m → ℝ) (e : ℝ) :
    ((Fintype.card κ).factorial : ℝ) * (e * (∑ i, w i • vecMulVec (a i) (a i)).det) =
      ∑ f : κ → m, (rowM a f).det ^ 2 * (e * ∏ k, w (f k)) := by
  rw [mul_left_comm, det_sum_vecMulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by rw [rowM]; ring

theorem integrand_le [DecidableEq κ] (hpr : p.HolderConjugate r) (hrq : r < q) (a : m → κ → ℝ)
    (u : κ → ℝ) :
    (C q / C r) ^ Fintype.card κ * (Real.exp (-hp p (dbl a) u) * (hess p (dbl a) u).det) ≤
      Real.exp (-cost r q p (dbl a) u) * (tmat r q p (dbl a) u).det := by
  classical
  have hk : (0 : ℝ) < (Fintype.card κ).factorial := by positivity
  refine le_of_mul_le_mul_left ?_ hk
  rw [hp_dbl, cost_dbl, hess_dbl, tmat_dbl, mul_left_comm, expand, expand, Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  by_cases hf : (rowM a f).det = 0
  · simp [hf]
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (term_le hpr hrq (inj_of_det hf) fun i => u ⬝ᵥ a i)
      (sq_nonneg _)

theorem integrand_lt [DecidableEq κ] (hpr : p.HolderConjugate r) (hrq : r < q) {a : m → κ → ℝ}
    {f : κ → m} (hf : (rowM a f).det ≠ 0) {j : m} (hj : j ∉ range f) (haj : a j ≠ 0)
    {u : κ → ℝ} (hu : u ∈ reg a) :
    (C q / C r) ^ Fintype.card κ * (Real.exp (-hp p (dbl a) u) * (hess p (dbl a) u).det) <
      Real.exp (-cost r q p (dbl a) u) * (tmat r q p (dbl a) u).det := by
  classical
  have hk : (0 : ℝ) < (Fintype.card κ).factorial := by positivity
  refine lt_of_mul_lt_mul_left ?_ hk.le
  rw [hp_dbl, cost_dbl, hess_dbl, tmat_dbl, mul_left_comm, expand, expand, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun f _ => ?_) ⟨f, Finset.mem_univ _, ?_⟩
  · by_cases hf : (rowM a f).det = 0
    · simp [hf]
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (term_le hpr hrq (inj_of_det hf) fun i => u ⬝ᵥ a i)
        (sq_nonneg _)
  · rw [mul_left_comm]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    refine term_lt hpr hrq (s := fun i => u ⬝ᵥ a i) (inj_of_det hf) (fun k => hu _ ?_) hj (hu _ haj)
    intro h0
    exact hf (Matrix.det_eq_zero_of_row_eq_zero k fun l => by simp [rowM, h0])

/-! ### Volumes -/

theorem gam_eq {q : ℝ} (hq : 0 < q) (n : ℕ) : gam q n = ENNReal.ofReal (Real.Gamma (n / q + 1)) := by
  have h0 : 0 < q⁻¹ * n + 1 := by positivity
  have h1 := Real.GammaIntegral_convergent h0
  have h2 : gam q n = ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-t) * t ^ (q⁻¹ * n + 1 - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, add_sub_cancel_right, Real.rpow_mul ht.le,
      Real.rpow_natCast]
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal h1, ← Real.Gamma_eq_integral h0,
    inv_mul_eq_div]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht : 0 < t := ht
  positivity

theorem isCompact_lqBody {q : ℝ} (hq : 0 < q) (b : m → κ → ℝ) : IsCompact (lqBody q 1 b) := by
  have h1 : IsCompact {c : m → ℝ | (∀ i, 0 ≤ c i) ∧ ∑ i, c i ^ q ≤ 1} := by
    refine (isCompact_univ_pi fun i => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ?_ ?_
    · rw [setOf_and]
      refine IsClosed.inter ?_ (isClosed_le (f := fun c : m → ℝ => ∑ i, c i ^ q)
        (g := fun _ => 1) ?_ continuous_const)
      · simp only [setOf_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      · exact continuous_finsetSum _ fun i _ =>
          (continuous_apply i).rpow_const fun _ => Or.inr hq.le
    · rintro c ⟨hc, hs⟩ i -
      refine ⟨hc i, ?_⟩
      have h2 : c i ^ q ≤ 1 := (Finset.single_le_sum (f := fun i => c i ^ q)
        (fun j _ => Real.rpow_nonneg (hc j) _) (Finset.mem_univ i)).trans hs
      by_contra h
      exact absurd h2 (not_le.2 (Real.one_lt_rpow (not_le.1 h) hq))
  have h2 := h1.image (f := fun c : m → ℝ => ∑ i, c i • b i) (by fun_prop)
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨c, a1, a2, a3⟩; exact ⟨c, ⟨a1, a2⟩, a3⟩
  · rintro ⟨c, ⟨a1, a2⟩, a3⟩; exact ⟨c, a1, a2, a3⟩

theorem ofReal_integrand_le [DecidableEq κ] (hpr : p.HolderConjugate r) (hrq : r < q)
    (a : m → κ → ℝ) :
    ENNReal.ofReal ((C q / C r) ^ Fintype.card κ) *
        (gam r (Fintype.card κ) * volume (lqBody r 1 (dbl a))) ≤
      gam q (Fintype.card κ) * volume (lqBody q 1 (dbl a)) := by
  have hr := hpr.symm.lt.le
  refine le_trans ?_ (le_gam_mul_volume hr (by linarith) hpr.lt (dbl a))
  rw [gam_mul_volume hpr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (pow_nonneg (ratio_pos hpr hrq).le _)]
  exact ENNReal.ofReal_le_ofReal (integrand_le hpr hrq a u)

theorem ofReal_integrand_lt [DecidableEq κ] (hpr : p.HolderConjugate r) (hrq : r < q)
    {a : m → κ → ℝ} {f : κ → m} (hf : (rowM a f).det ≠ 0) {j : m} (hj : j ∉ range f)
    (haj : a j ≠ 0) :
    ENNReal.ofReal ((C q / C r) ^ Fintype.card κ) *
        (gam r (Fintype.card κ) * volume (lqBody r 1 (dbl a))) <
      gam q (Fintype.card κ) * volume (lqBody q 1 (dbl a)) := by
  have hr := hpr.symm.lt.le
  have hfin : ENNReal.ofReal ((C q / C r) ^ Fintype.card κ) *
      (gam r (Fintype.card κ) * volume (lqBody r 1 (dbl a))) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (by rw [gam_eq (by linarith)]; exact ENNReal.ofReal_ne_top)
      (isCompact_lqBody (by linarith) _).measure_lt_top.ne)
  refine lt_of_lt_of_le ?_ (le_gam_mul_volume hr (by linarith) hpr.lt (dbl a))
  rw [gam_mul_volume hpr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hfin ⊢
  refine lintegral_strict_mono (NeZero.ne _) ?_ hfin ?_
  · refine Measurable.aemeasurable (Measurable.mul ?_
      (measurable_tmat_det hr (by linarith) hpr.lt _).ennreal_ofReal)
    exact (Real.continuous_exp.comp
      (cost_continuous hr (by linarith) hpr.lt (dbl a)).neg).measurable.ennreal_ofReal
  · have : ∀ᵐ u, u ∈ reg a := by
      rw [ae_iff]; exact volume_reg_compl a
    filter_upwards [this] with u hu
    have h1 := integrand_lt hpr hrq hf hj haj hu
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (pow_nonneg (ratio_pos hpr hrq).le _)]
    refine (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ?_ h1)).2 h1
    exact mul_nonneg (pow_nonneg (ratio_pos hpr hrq).le _)
      (mul_nonneg (Real.exp_pos _).le (det_hess_nonneg hpr.lt _ _))

/-- The volume of the unit ball of `ℓ_q`. -/
noncomputable def V (q : ℝ) (n : ℕ) : ℝ := (2 * C q) ^ n / Real.Gamma (n / q + 1)

theorem V_pos {q : ℝ} (hq : 0 < q) (n : ℕ) : 0 < V q n :=
  div_pos (pow_pos (by linarith [C_pos hq]) _) (Real.Gamma_pos_of_pos (by positivity))

theorem volume_ball {q : ℝ} (hq : 1 ≤ q) :
    volume {x : κ → ℝ | ∑ i, |x i| ^ q ≤ 1} = ENNReal.ofReal (V q (Fintype.card κ)) := by
  rcases isEmpty_or_nonempty κ with h | h
  · have : {x : κ → ℝ | ∑ i, |x i| ^ q ≤ 1} = univ := by ext; simp
    rw [this, V, volume_pi, Measure.pi_of_empty]; simp [Fintype.card_eq_zero]
  · have h1 := volume_sum_rpow_le κ hq 1
    have h2 : {x : κ → ℝ | (∑ i, |x i| ^ q) ^ (1 / q) ≤ 1} = {x | ∑ i, |x i| ^ q ≤ 1} := by
      ext x
      have h3 : 0 ≤ ∑ i, |x i| ^ q := by positivity
      have h4 := Real.rpow_le_rpow_iff h3 zero_le_one (show 0 < 1 / q by positivity)
      rwa [Real.one_rpow] at h4
    rw [← h2, h1, V, C]; simp

theorem vol_cross [DecidableEq κ] (hpr : p.HolderConjugate r) (hrq : r < q) (S : ℝ≥0∞) :
    gam q (Fintype.card κ) * (S * ENNReal.ofReal (V q (Fintype.card κ))) =
      ENNReal.ofReal (V r (Fintype.card κ)) * (ENNReal.ofReal ((C q / C r) ^ Fintype.card κ) *
        (gam r (Fintype.card κ) * S)) := by
  have hr := hpr.symm.pos
  have hq : 0 < q := by linarith
  have h1 : 0 < Real.Gamma (Fintype.card κ / q + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma (Fintype.card κ / r + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hCr := C_pos hr
  have e : ENNReal.ofReal (Real.Gamma (Fintype.card κ / q + 1)) *
      ENNReal.ofReal (V q (Fintype.card κ)) =
      ENNReal.ofReal (V r (Fintype.card κ)) * ENNReal.ofReal ((C q / C r) ^ Fintype.card κ) *
        ENNReal.ofReal (Real.Gamma (Fintype.card κ / r + 1)) := by
    rw [← ENNReal.ofReal_mul h1.le, ← ENNReal.ofReal_mul (V_pos hr _).le,
      ← ENNReal.ofReal_mul (mul_nonneg (V_pos hr _).le (pow_nonneg (ratio_pos hpr hrq).le _))]
    congr 1
    rw [V, V, mul_div_cancel₀ _ h1.ne', div_pow, mul_pow, mul_pow]
    field_simp
  rw [gam_eq hq, gam_eq hr, mul_left_comm, e]
  ring

/-- The comparison for `1 < r < q`. -/
theorem volume_le (hr : 1 < r) (hrq : r < q) (a : m → κ → ℝ) :
    volume (lqBody r 1 (dbl a)) * ENNReal.ofReal (V q (Fintype.card κ)) ≤
      volume (lqBody q 1 (dbl a)) * ENNReal.ofReal (V r (Fintype.card κ)) := by
  classical
  have hpr := (Real.HolderConjugate.conjExponent hr).symm
  have hg : gam q (Fintype.card κ) ≠ 0 := by
    rw [gam_eq (by linarith), Ne, ENNReal.ofReal_eq_zero, not_le]
    have : 0 < q := by linarith
    exact Real.Gamma_pos_of_pos (by positivity)
  have hg' : gam q (Fintype.card κ) ≠ ∞ := by
    rw [gam_eq (by linarith)]; exact ENNReal.ofReal_ne_top
  rw [← ENNReal.mul_le_mul_iff_right hg hg', vol_cross hpr hrq, mul_comm (volume _),
    mul_left_comm (gam q _)]
  exact mul_le_mul_right (ofReal_integrand_le hpr hrq a) _

theorem volume_lt [DecidableEq κ] (hr : 1 < r) (hrq : r < q) {a : m → κ → ℝ} {f : κ → m}
    (hf : (rowM a f).det ≠ 0) {j : m} (hj : j ∉ range f) (haj : a j ≠ 0) :
    volume (lqBody r 1 (dbl a)) * ENNReal.ofReal (V q (Fintype.card κ)) <
      volume (lqBody q 1 (dbl a)) * ENNReal.ofReal (V r (Fintype.card κ)) := by
  have hpr := (Real.HolderConjugate.conjExponent hr).symm
  have hg : gam q (Fintype.card κ) ≠ 0 := by
    rw [gam_eq (by linarith), Ne, ENNReal.ofReal_eq_zero, not_le]
    have : 0 < q := by linarith
    exact Real.Gamma_pos_of_pos (by positivity)
  have hg' : gam q (Fintype.card κ) ≠ ∞ := by
    rw [gam_eq (by linarith)]; exact ENNReal.ofReal_ne_top
  rw [← ENNReal.mul_lt_mul_iff_right hg hg', vol_cross hpr hrq, mul_comm (volume _),
    mul_left_comm (gam q _)]
  have hV := V_pos (q := r) (by linarith) (Fintype.card κ)
  refine (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hV).ne' ENNReal.ofReal_ne_top).2 ?_
  exact ofReal_integrand_lt hpr hrq hf hj haj

end LpProj
