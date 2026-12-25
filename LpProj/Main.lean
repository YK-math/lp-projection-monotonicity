module

public import LpProj.Projection

@[expose] public section

/-!
# The main theorem

The case of finite exponents greater than one is `volume_le` and `volume_lt`. The endpoints `1` and
`∞` follow from the inclusions between the balls and the continuity of their volume.
-/

open MeasureTheory Set Matrix Module Filter Topology
open scoped ENNReal

namespace LpProj

variable {m : Type*} [Fintype m]

theorem tendsto_V {l : Filter ℝ} {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (h : Tendsto (fun t : ℝ => t⁻¹) l (𝓝 x)) :
    Tendsto (fun t => V t n) l (𝓝 ((2 * Real.Gamma (x + 1)) ^ n / Real.Gamma (n * x + 1))) := by
  have hc : ∀ y : ℝ, 0 ≤ y → ContinuousAt Real.Gamma (y + 1) := fun y hy =>
    (Real.differentiableAt_Gamma fun k h => by
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith).continuousAt
  have h1 : Tendsto (fun t : ℝ => Real.Gamma (t⁻¹ + 1)) l (𝓝 (Real.Gamma (x + 1))) :=
    (hc x hx).tendsto.comp (h.add_const 1)
  have h2 : Tendsto (fun t : ℝ => Real.Gamma (n * t⁻¹ + 1)) l (𝓝 (Real.Gamma (n * x + 1))) :=
    (hc (n * x) (by positivity)).tendsto.comp ((h.const_mul (n : ℝ)).add_const 1)
  have h3 := ((h1.const_mul 2).pow n).div h2 (Real.Gamma_pos_of_pos (by positivity)).ne'
  refine h3.congr fun t => ?_
  simp only [Pi.div_apply, V, C, one_div, div_eq_mul_inv, one_mul]

theorem tendsto_V_one (n : ℕ) : Tendsto (fun t => V t n) (𝓝[>] 1) (𝓝 (V 1 n)) := by
  have h := tendsto_V (l := 𝓝[>] 1) zero_le_one n (by
    simpa using ((continuousAt_inv₀ (one_ne_zero (α := ℝ))).tendsto.mono_left nhdsWithin_le_nhds))
  simpa [V, C] using h

theorem tendsto_V_top (n : ℕ) : Tendsto (fun t => V t n) atTop (𝓝 (2 ^ n)) := by
  simpa using tendsto_V le_rfl n tendsto_inv_atTop_zero

variable (E : Submodule ℝ (Eu m))

theorem ofReal_V_ne {q : ℝ} (hq : 1 ≤ q) (n : ℕ) : ENNReal.ofReal (V q n) ≠ 0 := by
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact V_pos (by linarith) n

theorem projVol_mono_one {t : ℝ} (ht : 1 ≤ t) :
    projVol (ENNReal.ofReal 1) E ≤ projVol (ENNReal.ofReal t) E := by
  rw [projVol_eq, projVol_eq, B_real one_pos, B_real (by linarith)]
  exact measure_mono (image_mono (B_mono_real one_pos ht))

theorem projVol_mono_top {t : ℝ} (ht : 0 < t) :
    projVol (ENNReal.ofReal t) E ≤ projVol ∞ E := by
  rw [projVol_eq, projVol_eq, B_real ht, B_top]
  exact measure_mono (image_mono fun x hx i => abs_le_of_sum ht hx i)

/-- The ratio of volumes for a real exponent. -/
theorem ratio_real {q : ℝ} (hq : 1 ≤ q) :
    projVol (ENNReal.ofReal q) E / ballVol (ENNReal.ofReal q) (finrank ℝ E) =
      projVol (ENNReal.ofReal q) E / ENNReal.ofReal (V q (finrank ℝ E)) := by
  rw [ballVol_real hq]

theorem div_le_div_cross {a b c d : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (hd : d ≠ 0) (hd' : d ≠ ∞)
    (h : a * d ≤ b * c) : a / c ≤ b / d := by
  rw [ENNReal.div_le_iff hc hc', ← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (.inl hd) (.inl hd')]
  exact h

theorem div_lt_div_cross {a b c d : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (hd : d ≠ 0) (hd' : d ≠ ∞)
    (h : a * d < b * c) : a / c < b / d := by
  rw [ENNReal.div_lt_iff (.inl hc) (.inl hc'), ← ENNReal.mul_div_right_comm,
    ENNReal.lt_div_iff_mul_lt (.inl hd) (.inl hd')]
  exact h

theorem ratio_le_real {r q : ℝ} (hr : 1 < r) (hrq : r < q) :
    projVol (ENNReal.ofReal r) E / ballVol (ENNReal.ofReal r) (finrank ℝ E) ≤
      projVol (ENNReal.ofReal q) E / ballVol (ENNReal.ofReal q) (finrank ℝ E) := by
  rw [ratio_real E hr.le, ratio_real E (by linarith), projVol_real E (by linarith),
    projVol_real E (by linarith)]
  refine div_le_div_cross (ofReal_V_ne hr.le _) ENNReal.ofReal_ne_top
    (ofReal_V_ne (by linarith) _) ENNReal.ofReal_ne_top ?_
  simpa using volume_le hr hrq (gen E)

theorem ratio_lt_real (h : ¬IsCoordinate E) {r q : ℝ} (hr : 1 < r) (hrq : r < q) :
    projVol (ENNReal.ofReal r) E / ballVol (ENNReal.ofReal r) (finrank ℝ E) <
      projVol (ENNReal.ofReal q) E / ballVol (ENNReal.ofReal q) (finrank ℝ E) := by
  obtain ⟨f, hf, j, hj, haj⟩ := exists_extra E h
  rw [ratio_real E hr.le, ratio_real E (by linarith), projVol_real E (by linarith),
    projVol_real E (by linarith)]
  refine div_lt_div_cross (ofReal_V_ne hr.le _) ENNReal.ofReal_ne_top
    (ofReal_V_ne (by linarith) _) ENNReal.ofReal_ne_top ?_
  simpa using volume_lt hr hrq hf hj haj

theorem ratio_one_le {q : ℝ} (hq : 1 < q) :
    projVol (ENNReal.ofReal 1) E / ballVol (ENNReal.ofReal 1) (finrank ℝ E) ≤
      projVol (ENNReal.ofReal q) E / ballVol (ENNReal.ofReal q) (finrank ℝ E) := by
  set R := projVol (ENNReal.ofReal q) E / ballVol (ENNReal.ofReal q) (finrank ℝ E)
  rw [ratio_real E le_rfl, ENNReal.div_le_iff (ofReal_V_ne le_rfl _) ENNReal.ofReal_ne_top]
  have h1 : Tendsto (fun t => R * ENNReal.ofReal (V t (finrank ℝ E))) (𝓝[>] 1)
      (𝓝 (R * ENNReal.ofReal (V 1 (finrank ℝ E)))) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_V_one _)) (.inl (ofReal_V_ne le_rfl _))
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT hq] with t ht
  refine (projVol_mono_one E ht.1.le).trans ?_
  have h2 := ratio_le_real E ht.1 ht.2
  rwa [ratio_real E ht.1.le, ENNReal.div_le_iff (ofReal_V_ne ht.1.le _) ENNReal.ofReal_ne_top] at h2

theorem ratio_le_top {r : ℝ} (hr : 1 < r) :
    projVol (ENNReal.ofReal r) E / ballVol (ENNReal.ofReal r) (finrank ℝ E) ≤
      projVol ∞ E / ballVol ∞ (finrank ℝ E) := by
  set R := projVol (ENNReal.ofReal r) E / ballVol (ENNReal.ofReal r) (finrank ℝ E)
  have h0 : ENNReal.ofReal (2 ^ finrank ℝ E) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [ballVol_top, ENNReal.le_div_iff_mul_le (.inl h0) (.inl ENNReal.ofReal_ne_top)]
  have h1 : Tendsto (fun t => R * ENNReal.ofReal (V t (finrank ℝ E))) atTop
      (𝓝 (R * ENNReal.ofReal (2 ^ finrank ℝ E))) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_V_top _)) (.inl h0)
  refine le_of_tendsto h1 ?_
  filter_upwards [eventually_gt_atTop r] with t ht
  refine le_trans ?_ (projVol_mono_top E (t := t) (by linarith))
  have h2 := ratio_le_real E hr ht
  rwa [ratio_real E (hr.trans ht).le, ENNReal.le_div_iff_mul_le
    (.inl (ofReal_V_ne (hr.trans ht).le _)) (.inl ENNReal.ofReal_ne_top)] at h2

/-- Unless `E` is a coordinate subspace, the normalised volume of the projection of the unit ball of
`ℓ_p` onto `E` is strictly increasing in `p ∈ [1, ∞]`. -/
theorem ratio_strictMonoOn (h : ¬IsCoordinate E) :
    StrictMonoOn (fun p => projVol p E / ballVol p (finrank ℝ E)) (Ici 1) := by
  -- it suffices to go up from every finite exponent and to treat the first exponent `1` separately
  have key : ∀ r : ℝ, 1 < r → ∀ q : ℝ≥0∞, ENNReal.ofReal r < q →
      projVol (ENNReal.ofReal r) E / ballVol (ENNReal.ofReal r) (finrank ℝ E) <
        projVol q E / ballVol q (finrank ℝ E) := by
    intro r hr q hq
    rcases eq_or_ne q ∞ with rfl | hqt
    · exact (ratio_lt_real E h hr (lt_add_one r)).trans_le (ratio_le_top E (by linarith))
    · rw [← ENNReal.ofReal_toReal hqt] at hq ⊢
      exact ratio_lt_real E h hr (ENNReal.ofReal_lt_ofReal_iff'.1 hq).1
  intro p hp q _ hpq
  rw [mem_Ici] at hp
  have hpt : p ≠ ∞ := hpq.ne_top
  change projVol p E / ballVol p (finrank ℝ E) < projVol q E / ballVol q (finrank ℝ E)
  rcases hp.eq_or_lt with rfl | hp1
  · obtain ⟨s, h1, h2⟩ := exists_between hpq
    have hs : s ≠ ∞ := h2.ne_top
    rw [← ENNReal.ofReal_toReal hs] at h1 h2
    rw [← ENNReal.ofReal_one] at h1 ⊢
    have h3 := (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
    exact (ratio_one_le E h3).trans_lt (key _ h3 _ h2)
  · rw [← ENNReal.ofReal_toReal hpt] at hp1 hpq ⊢
    rw [← ENNReal.ofReal_one] at hp1
    exact key _ (ENNReal.ofReal_lt_ofReal_iff'.1 hp1).1 _ hpq

theorem ballVol_ne {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) : ballVol p n ≠ 0 ∧ ballVol p n ≠ ∞ := by
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [ballVol_top]
    exact ⟨by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity, ENNReal.ofReal_ne_top⟩
  · have hq : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
    rw [← ENNReal.ofReal_toReal hpt, ballVol_real hq]
    exact ⟨ofReal_V_ne hq _, ENNReal.ofReal_ne_top⟩

/-- For a coordinate subspace the normalised volume is constant. -/
theorem ratio_eq_one (h : IsCoordinate E) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    projVol p E / ballVol p (finrank ℝ E) = 1 := by
  rw [projVol_of_isCoordinate E h hp]
  exact ENNReal.div_self (ballVol_ne hp _).1 (ballVol_ne hp _).2

theorem ratio_two : projVol 2 E / ballVol 2 (finrank ℝ E) = 1 := by
  rw [projVol_two]
  exact ENNReal.div_self (ballVol_ne one_le_two _).1 (ballVol_ne one_le_two _).2

theorem projVol_lt (h : ¬IsCoordinate E) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp2 : p < 2) :
    projVol p E < ballVol p (finrank ℝ E) := by
  have h1 : projVol p E / ballVol p (finrank ℝ E) < projVol 2 E / ballVol 2 (finrank ℝ E) :=
    ratio_strictMonoOn E h hp (mem_Ici.2 one_le_two) hp2
  rw [ratio_two, ENNReal.div_lt_iff (.inl (ballVol_ne hp _).1) (.inl (ballVol_ne hp _).2),
    one_mul] at h1
  exact h1

theorem lt_projVol (h : ¬IsCoordinate E) {p : ℝ≥0∞} (hp2 : 2 < p) :
    ballVol p (finrank ℝ E) < projVol p E := by
  have hp : 1 ≤ p := one_le_two.trans hp2.le
  have h1 : projVol 2 E / ballVol 2 (finrank ℝ E) < projVol p E / ballVol p (finrank ℝ E) :=
    ratio_strictMonoOn E h (mem_Ici.2 one_le_two) hp hp2
  rw [ratio_two, ENNReal.lt_div_iff_mul_lt (.inl (ballVol_ne hp _).1) (.inl (ballVol_ne hp _).2),
    one_mul] at h1
  exact h1

/-- For `1 ≤ p ≤ 2` the projection is not larger than the unit ball of the same dimension. -/
theorem projVol_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    projVol p E ≤ ballVol p (finrank ℝ E) := by
  by_cases h : IsCoordinate E
  · exact (projVol_of_isCoordinate E h hp).le
  · rcases hp2.eq_or_lt with rfl | hp2
    · exact (projVol_two E).le
    · exact (projVol_lt E h hp hp2).le

/-- For `2 ≤ p ≤ ∞` the projection is not smaller than the unit ball of the same dimension. -/
theorem le_projVol {p : ℝ≥0∞} (hp2 : 2 ≤ p) : ballVol p (finrank ℝ E) ≤ projVol p E := by
  by_cases h : IsCoordinate E
  · exact (projVol_of_isCoordinate E h (one_le_two.trans hp2)).ge
  · rcases hp2.eq_or_lt with rfl | hp2
    · exact (projVol_two E).ge
    · exact (lt_projVol E h hp2).le

/-- For `p ≠ 2` equality holds only for coordinate subspaces. -/
theorem projVol_eq_iff {p : ℝ≥0∞} (hp : 1 ≤ p) (hp2 : p ≠ 2) :
    projVol p E = ballVol p (finrank ℝ E) ↔ IsCoordinate E := by
  refine ⟨fun h => ?_, fun h => projVol_of_isCoordinate E h hp⟩
  by_contra hcon
  rcases lt_or_gt_of_ne hp2 with h2 | h2
  · exact (projVol_lt E hcon hp h2).ne h
  · exact (lt_projVol E hcon h2).ne' h

end LpProj
