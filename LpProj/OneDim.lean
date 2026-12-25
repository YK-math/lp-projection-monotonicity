module

public import Mathlib

@[expose] public section

/-!
# Transport between the densities `exp (-|x| ^ q)`

`G q X` is the integral of `exp (-|x| ^ q)` over `[0, X]`, and `C q` is its limit for `X → ∞`.
For `r < q` there is an increasing map `T` with `G q (T x) / C q = G r x / C r`, and it satisfies
`T x ^ q < x ^ r` for `x > 0`.
-/

open MeasureTheory Set Filter Topology

namespace LpProj

/-- The integral of `exp (-|x| ^ q)` over `[0, X]`. -/
noncomputable def G (q X : ℝ) : ℝ := ∫ x in (0 : ℝ)..X, Real.exp (-|x| ^ q)

/-- The integral of `exp (-|x| ^ q)` over the half-line. -/
noncomputable def C (q : ℝ) : ℝ := Real.Gamma (1 / q + 1)

theorem C_pos {q : ℝ} (hq : 0 < q) : 0 < C q := Real.Gamma_pos_of_pos (by positivity)

theorem continuous_dens {q : ℝ} (hq : 0 < q) : Continuous fun x : ℝ => Real.exp (-|x| ^ q) :=
  Real.continuous_exp.comp ((continuous_abs.rpow_const fun _ => Or.inr hq.le).neg)

theorem hasStrictDerivAt_G {q : ℝ} (hq : 0 < q) (X : ℝ) :
    HasStrictDerivAt (G q) (Real.exp (-|X| ^ q)) X :=
  (continuous_dens hq).integral_hasStrictDerivAt 0 X

theorem continuous_G {q : ℝ} (hq : 0 < q) : Continuous (G q) :=
  continuous_iff_continuousAt.2 fun X => (hasStrictDerivAt_G hq X).hasDerivAt.continuousAt

theorem strictMono_G {q : ℝ} (hq : 0 < q) : StrictMono (G q) :=
  strictMono_of_hasDerivAt_pos (fun X => (hasStrictDerivAt_G hq X).hasDerivAt)
    fun _ => Real.exp_pos _

@[simp] theorem G_zero (q : ℝ) : G q 0 = 0 := by simp [G]

theorem G_neg (q X : ℝ) : G q (-X) = -G q X := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := X) fun x : ℝ => Real.exp (-|x| ^ q)
  simp only [abs_neg, neg_zero] at h
  rw [G, G, h, intervalIntegral.integral_symm]

theorem tendsto_G {q : ℝ} (hq : 1 ≤ q) : Tendsto (G q) atTop (𝓝 (C q)) := by
  have hq0 : 0 < q := by linarith
  have e : EqOn (fun x : ℝ => Real.exp (-|x| ^ q)) (fun x => Real.exp (-x ^ q)) (Ioi 0) := by
    intro x hx
    simp only [abs_of_pos (show 0 < x from hx)]
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-|x| ^ q)) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_rpow (p := q) (s := 0) (by norm_num) hq0
    simp only [Real.rpow_zero, one_mul] at this
    exact this.congr_fun e.symm measurableSet_Ioi
  have h := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_exp_neg_rpow hq0] at h
  exact h

theorem G_lt {q : ℝ} (hq : 1 ≤ q) (X : ℝ) : G q X < C q :=
  (strictMono_G (by linarith) (lt_add_one X)).trans_le
    ((strictMono_G (by linarith)).monotone.ge_of_tendsto (tendsto_G hq) _)

theorem neg_lt_G {q : ℝ} (hq : 1 ≤ q) (X : ℝ) : -C q < G q X := by
  have := G_lt hq (-X)
  rw [G_neg] at this; linarith

theorem exists_transport {r q : ℝ} (hr : 1 ≤ r) (hq : 1 ≤ q) (x : ℝ) :
    ∃ y, G q y / C q = G r x / C r := by
  have hCr := C_pos (q := r) (by linarith)
  have hCq := C_pos (q := q) (by linarith)
  have h1 : G r x / C r * C q < C q := by
    have : G r x / C r < 1 := (div_lt_one hCr).2 (G_lt hr x)
    nlinarith
  have h2 : -(G r x / C r * C q) < C q := by
    have : -1 < G r x / C r := by rw [lt_div_iff₀ hCr]; linarith [neg_lt_G hr x]
    nlinarith
  obtain ⟨b, hb⟩ := ((tendsto_G hq).eventually (lt_mem_nhds h1)).exists
  obtain ⟨a, ha⟩ := ((tendsto_G hq).eventually (lt_mem_nhds h2)).exists
  obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge (continuous_G (q := q) (by linarith))
    (c := G r x / C r * C q) ⟨-a, by rw [G_neg]; linarith⟩ ⟨b, hb.le⟩
  exact ⟨y, by rw [hy, mul_div_cancel_right₀ _ hCq.ne']⟩

/-- The increasing map that transports the normalised density with exponent `r` to the one with
exponent `q`. -/
noncomputable def T (r q x : ℝ) : ℝ :=
  if h : 1 ≤ r ∧ 1 ≤ q then (exists_transport h.1 h.2 x).choose else 0

/-- The derivative of `T r q`. -/
noncomputable def T' (r q x : ℝ) : ℝ :=
  C q / C r * Real.exp (-|x| ^ r) * Real.exp (|T r q x| ^ q)

variable {r q : ℝ}

theorem T_spec (hr : 1 ≤ r) (hq : 1 ≤ q) (x : ℝ) : G q (T r q x) / C q = G r x / C r := by
  rw [T, dite_eq_left ⟨hr, hq⟩]; exact (exists_transport hr hq x).choose_spec

theorem T_strictMono (hr : 1 ≤ r) (hq : 1 ≤ q) : StrictMono (T r q) := by
  intro x y h
  have hCr := C_pos (q := r) (by linarith)
  have hCq := C_pos (q := q) (by linarith)
  have h1 : G r x / C r < G r y / C r :=
    div_lt_div_of_pos_right (strictMono_G (by linarith) h) hCr
  rw [← T_spec hr hq, ← T_spec hr hq, div_lt_div_iff_of_pos_right hCq] at h1
  exact (strictMono_G (by linarith)).lt_iff_lt.1 h1

theorem T_surjective (hr : 1 ≤ r) (hq : 1 ≤ q) : Function.Surjective (T r q) := by
  intro y
  have hCq := C_pos (q := q) (by linarith)
  obtain ⟨x, hx⟩ := exists_transport hq hr y
  refine ⟨x, ?_⟩
  have h := T_spec hr hq x
  rw [hx, div_left_inj₀ hCq.ne'] at h
  exact (strictMono_G (by linarith)).injective h

theorem T_continuous (hr : 1 ≤ r) (hq : 1 ≤ q) : Continuous (T r q) :=
  (T_strictMono hr hq).monotone.continuous_of_surjective (T_surjective hr hq)

theorem T_zero (hr : 1 ≤ r) (hq : 1 ≤ q) : T r q 0 = 0 := by
  have hCq := C_pos (q := q) (by linarith)
  have h := T_spec hr hq 0
  rw [G_zero, zero_div, div_eq_zero_iff, or_iff_left hCq.ne'] at h
  exact (strictMono_G (q := q) (by linarith)).injective (h.trans (G_zero q).symm)

theorem T_pos (hr : 1 ≤ r) (hq : 1 ≤ q) {x : ℝ} (hx : 0 < x) : 0 < T r q x := by
  have := T_strictMono hr hq hx
  rwa [T_zero hr hq] at this

theorem T_nonneg (hr : 1 ≤ r) (hq : 1 ≤ q) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ T r q x := by
  have := (T_strictMono hr hq).monotone hx
  rwa [T_zero hr hq] at this

theorem T'_pos (hr : 1 ≤ r) (hq : 1 ≤ q) (x : ℝ) : 0 < T' r q x := by
  have hCr := C_pos (q := r) (by linarith)
  have hCq := C_pos (q := q) (by linarith)
  unfold T'; positivity

theorem T'_continuous (hr : 1 ≤ r) (hq : 1 ≤ q) : Continuous (T' r q) := by
  have h1 := continuous_dens (q := r) (by linarith)
  have h2 : Continuous fun x => |T r q x| ^ q :=
    (T_continuous hr hq).abs.rpow_const fun _ => Or.inr (by linarith)
  exact (continuous_const.mul h1).mul (Real.continuous_exp.comp h2)

theorem T_hasDerivAt (hr : 1 ≤ r) (hq : 1 ≤ q) (x : ℝ) : HasDerivAt (T r q) (T' r q x) x := by
  have hCr := C_pos (q := r) (by linarith)
  have hCq := C_pos (q := q) (by linarith)
  have hs := hasStrictDerivAt_G (q := q) (by linarith) (T r q x)
  have hne := (Real.exp_pos (-|T r q x| ^ q)).ne'
  have hG : ∀ y, G q (T r q y) = C q / C r * G r y := by
    intro y
    have := T_spec hr hq y
    field_simp at this ⊢
    linarith
  have h1 := hs.to_localInverse hne
  have h2 : HasDerivAt (fun y => C q / C r * G r y) (C q / C r * Real.exp (-|x| ^ r)) x :=
    (hasStrictDerivAt_G (by linarith) x).hasDerivAt.const_mul _
  have h3 := HasDerivAt.comp x (by rw [← hG]; exact h1.hasDerivAt) h2
  have h4 : T r q =ᶠ[𝓝 x]
      (hs.localInverse (G q) _ _ hne) ∘ fun y => C q / C r * G r y := by
    have h5 := (hs.hasStrictFDerivAt_equiv hne).eventually_left_inverse
    filter_upwards [(T_continuous hr hq).continuousAt.eventually h5] with y hy
    rw [Function.comp_apply, ← hG]
    exact hy.symm
  refine (h3.congr_of_eventuallyEq h4).congr_deriv ?_
  rw [T', ← Real.exp_neg, neg_neg]; ring

/-- The comparison of the two normalised densities at corresponding points. -/
theorem G_lt_G (hr : 1 ≤ r) (hrq : r < q) {y : ℝ} (hy : 0 < y) :
    G r (y ^ (q / r)) / C r < G q y / C q := by
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  have hCr := C_pos hr0
  have hCq := C_pos hq0
  set θ := q / r with hθ
  have hθ1 : 1 < θ := (one_lt_div hr0).2 hrq
  have hθ0 : 0 < θ := by linarith
  let D : ℝ → ℝ := fun y => G q y / C q - G r (y ^ θ) / C r
  have hDc : ContinuousOn D (Ici 0) := by
    refine Continuous.continuousOn ?_
    exact ((continuous_G hq0).div_const _).sub
      (((continuous_G hr0).comp (Real.continuous_rpow_const hθ0.le)).div_const _)
  have hD0 : D 0 = 0 := by simp [D, Real.zero_rpow hθ0.ne']
  have hDd : ∀ y, 0 < y → HasDerivAt D
      (Real.exp (-y ^ q) * (1 / C q - θ * y ^ (θ - 1) / C r)) y := by
    intro y hy
    have h1 := ((hasStrictDerivAt_G hq0 y).hasDerivAt).div_const (C q)
    have h2 := (((hasStrictDerivAt_G hr0 (y ^ θ)).hasDerivAt).comp y
      (Real.hasDerivAt_rpow_const (p := θ) (Or.inl hy.ne'))).div_const (C r)
    refine (h1.sub h2).congr_deriv ?_
    rw [abs_of_pos hy, abs_of_pos (Real.rpow_pos_of_pos hy _), ← Real.rpow_mul hy.le, hθ,
      div_mul_cancel₀ _ hr0.ne']
    ring
  -- the turning point
  let y₀ : ℝ := (C r / (θ * C q)) ^ (θ - 1)⁻¹
  have hb : 0 < C r / (θ * C q) := by positivity
  have hy₀ : 0 < y₀ := Real.rpow_pos_of_pos hb _
  have hy₀' : y₀ ^ (θ - 1) = C r / (θ * C q) := by
    rw [← Real.rpow_mul hb.le, inv_mul_cancel₀ (by linarith), Real.rpow_one]
  have hval : θ * y₀ ^ (θ - 1) / C r = 1 / C q := by rw [hy₀']; field_simp
  have hinc : StrictMonoOn D (Icc 0 y₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hDc.mono Icc_subset_Ici_self) ?_
    intro y hy
    rw [interior_Icc] at hy
    rw [(hDd y hy.1).deriv]
    refine mul_pos (Real.exp_pos _) (sub_pos.2 ?_)
    rw [← hval]
    have := Real.rpow_lt_rpow hy.1.le hy.2 (show 0 < θ - 1 by linarith)
    gcongr
  have hdec : StrictAntiOn D (Ici y₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) (hDc.mono (Ici_subset_Ici.2 hy₀.le)) ?_
    intro y hy
    rw [interior_Ici] at hy
    have hy' : y₀ < y := hy
    rw [(hDd y (hy₀.trans hy')).deriv]
    refine mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.2 ?_)
    rw [← hval]
    have := Real.rpow_lt_rpow hy₀.le hy' (show 0 < θ - 1 by linarith)
    gcongr
  have hlim : Tendsto D atTop (𝓝 0) := by
    have h1 := (tendsto_G (q := q) (by linarith)).div_const (C q)
    have h2 := ((tendsto_G hr).comp (tendsto_rpow_atTop hθ0)).div_const (C r)
    have h3 := h1.sub h2
    rw [div_self hCq.ne', div_self hCr.ne', sub_self] at h3
    exact h3
  have hpos : 0 < D y := by
    rcases le_total y y₀ with h | h
    · have := hinc ⟨le_rfl, hy₀.le⟩ ⟨hy.le, h⟩ hy
      rwa [hD0] at this
    · have h1 : D (y + 1) < D y :=
        hdec h (show y₀ ≤ y + 1 by linarith) (lt_add_one y)
      refine lt_of_le_of_lt ?_ h1
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop (y + 1)] with z hz
      exact hdec.antitoneOn (show y₀ ≤ y + 1 by linarith) (show y₀ ≤ z by linarith) hz
  exact sub_pos.1 hpos

theorem T_rpow_lt (hr : 1 ≤ r) (hrq : r < q) {x : ℝ} (hx : 0 < x) : T r q x ^ q < x ^ r := by
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  have hq : 1 ≤ q := by linarith
  have hCq := C_pos hq0
  have hy : 0 < x ^ (r / q) := Real.rpow_pos_of_pos hx _
  have h := G_lt_G hr hrq hy
  rw [← Real.rpow_mul hx.le, show r / q * (q / r) = 1 by field_simp, Real.rpow_one,
    ← T_spec hr hq, div_lt_div_iff_of_pos_right hCq] at h
  have h1 := (strictMono_G hq0).lt_iff_lt.1 h
  have h2 := Real.rpow_lt_rpow (T_nonneg hr hq hx.le) h1 hq0
  rwa [← Real.rpow_mul hx.le, div_mul_cancel₀ _ hq0.ne'] at h2

end LpProj
