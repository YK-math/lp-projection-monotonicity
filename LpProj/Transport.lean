module

public import LpProj.BodyVolume
public import LpProj.OneDim

@[expose] public section

/-!
# A lower bound for the volume of the `ℓ_q` body

The gradient map for the exponent `r` is composed with the transport `T r q` in every coordinate.
This gives an injective map into the `ℓ_q` body, and hence a lower bound for its volume.
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal Pointwise

namespace LpProj

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The coefficient of `b i` in the transported gradient map. -/
noncomputable def cf (r q p s : ℝ) : ℝ := T r q (max s 0 ^ (p - 1))

/-- The derivative of `cf`. -/
noncomputable def tw (r q p s : ℝ) : ℝ := T' r q (max s 0 ^ (p - 1)) * wt p s

/-- The transported gradient map. -/
noncomputable def tmap (r q p : ℝ) (b : ι → κ → ℝ) (u : κ → ℝ) : κ → ℝ :=
  ∑ i, cf r q p (u ⬝ᵥ b i) • b i

/-- The derivative of the transported gradient map. -/
noncomputable def tmat (r q p : ℝ) (b : ι → κ → ℝ) (u : κ → ℝ) : Matrix κ κ ℝ :=
  ∑ i, tw r q p (u ⬝ᵥ b i) • vecMulVec (b i) (b i)

/-- The sum of the `q`-th powers of the coefficients. -/
noncomputable def cost (r q p : ℝ) (b : ι → κ → ℝ) (u : κ → ℝ) : ℝ :=
  ∑ i, cf r q p (u ⬝ᵥ b i) ^ q

variable {r q p : ℝ}

theorem cf_nonneg (hr : 1 ≤ r) (hq : 1 ≤ q) (s : ℝ) : 0 ≤ cf r q p s :=
  T_nonneg hr hq (Real.rpow_nonneg (le_max_right _ _) _)

theorem cf_continuous (hr : 1 ≤ r) (hq : 1 ≤ q) (hp : 1 < p) : Continuous (cf r q p) :=
  (T_continuous hr hq).comp
    ((continuous_id.max continuous_const).rpow_const fun _ => Or.inr (by linarith))

theorem tw_nonneg (hr : 1 ≤ r) (hq : 1 ≤ q) (hp : 1 < p) (s : ℝ) : 0 ≤ tw r q p s :=
  mul_nonneg (T'_pos hr hq _).le (wt_nonneg hp s)

theorem measurable_wt (p : ℝ) : Measurable (wt p) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem tw_measurable (hr : 1 ≤ r) (hq : 1 ≤ q) (hp : 1 < p) : Measurable (tw r q p) :=
  ((T'_continuous hr hq).comp ((continuous_id.max continuous_const).rpow_const
    fun _ => Or.inr (by linarith))).measurable.mul (measurable_wt p)

theorem cf_hasDerivAt (hr : 1 ≤ r) (hq : 1 ≤ q) (hp : 1 < p) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (cf r q p) (tw r q p s) s :=
  (T_hasDerivAt hr hq _).comp s (hasDerivAt_wt hp hs)

theorem tmat_mulVec (b : ι → κ → ℝ) (u v : κ → ℝ) :
    tmat r q p b u *ᵥ v = ∑ i, (tw r q p (u ⬝ᵥ b i) * (v ⬝ᵥ b i)) • b i := by
  ext k
  simp only [tmat, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun j _ => by ring

theorem tmap_hasFDerivAt [DecidableEq κ] (hr : 1 ≤ r) (hq : 1 ≤ q) (hp : 1 < p) {b : ι → κ → ℝ}
    {u : κ → ℝ} (hu : u ∈ reg b) :
    HasFDerivAt (tmap r q p b)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (tmat r q p b u))) u := by
  have h : ∀ i ∈ Finset.univ, HasFDerivAt (fun u : κ → ℝ => cf r q p (u ⬝ᵥ b i) • b i)
      ((tw r q p (u ⬝ᵥ b i) • dotL (b i)).smulRight (b i)) u := by
    intro i _
    by_cases hb : b i = 0
    · simp only [hb, smul_zero]
      convert hasFDerivAt_const (0 : κ → ℝ) u using 1
      ext; simp
    · have := (cf_hasDerivAt hr hq hp (hu i hb)).comp_hasFDerivAt u (dotL (b i)).hasFDerivAt
      exact this.smul_const (b i)
  have h2 := HasFDerivAt.fun_sum h
  have e : tmap r q p b = fun u : κ → ℝ => ∑ i, cf r q p (u ⬝ᵥ b i) • b i := rfl
  rw [e]
  convert h2 using 1
  ext v k
  simp [tmat_mulVec]

theorem tmap_dot (b : ι → κ → ℝ) (u v : κ → ℝ) :
    v ⬝ᵥ tmap r q p b u = ∑ i, cf r q p (u ⬝ᵥ b i) * (v ⬝ᵥ b i) := by
  simp [tmap, dotProduct_sum, dotProduct_smul]

theorem cf_mono (hr : 1 ≤ r) (hq : 1 ≤ q) (hp : 1 < p) : Monotone (cf r q p) := fun _ _ h =>
  (T_strictMono hr hq).monotone
    (Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 h) (by linarith))

theorem tmap_injOn [DecidableEq κ] (hr : 1 ≤ r) (hq : 1 ≤ q) (hp : 1 < p) (b : ι → κ → ℝ) :
    InjOn (tmap r q p b) {u | (tmat r q p b u).det ≠ 0} := by
  intro u hu v _ huv
  have h0 : ∑ i, (cf r q p (u ⬝ᵥ b i) - cf r q p (v ⬝ᵥ b i)) * (u ⬝ᵥ b i - v ⬝ᵥ b i) = 0 := by
    have e1 := tmap_dot (r := r) (q := q) (p := p) b u (u - v)
    have e2 := tmap_dot (r := r) (q := q) (p := p) b v (u - v)
    rw [huv, e2] at e1
    simp only [sub_mul, Finset.sum_sub_distrib]
    simp only [sub_dotProduct] at e1
    linarith
  have hm : ∀ s t : ℝ, 0 ≤ (cf r q p s - cf r q p t) * (s - t) := by
    intro s t
    rcases le_total s t with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (cf_mono hr hq hp h)) (sub_nonpos.2 h)
    · exact mul_nonneg (sub_nonneg.2 (cf_mono hr hq hp h)) (sub_nonneg.2 h)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hm _ _).1 h0
  have h2 : tmat r q p b u *ᵥ (u - v) = 0 := by
    rw [tmat_mulVec]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [sub_dotProduct]
    by_cases hs : 0 < u ⬝ᵥ b i
    · rcases mul_eq_zero.1 (h1 i hi) with h | h
      · rw [← pos_rpow_inj (show 0 < p - 1 by linarith)
          ((T_strictMono hr hq).injective (sub_eq_zero.1 h)) hs]; simp
      · rw [h]; simp
    · simp [tw, wt, hs]
  exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hu h2)

theorem tmat_det_nonneg [DecidableEq κ] (hr : 1 ≤ r) (hq : 1 ≤ q) (hp : 1 < p) (b : ι → κ → ℝ)
    (u : κ → ℝ) : 0 ≤ (tmat r q p b u).det := by
  classical
  have h := det_sum_vecMulVec (fun i => tw r q p (u ⬝ᵥ b i)) b
  have h2 : 0 ≤ ((Fintype.card κ).factorial : ℝ) * (tmat r q p b u).det := by
    rw [tmat, h]
    exact Finset.sum_nonneg fun f _ => mul_nonneg (sq_nonneg _)
      (Finset.prod_nonneg fun k _ => tw_nonneg hr hq hp _)
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h2

theorem measurable_tmat_det [DecidableEq κ] (hr : 1 ≤ r) (hq : 1 ≤ q) (hp : 1 < p)
    (b : ι → κ → ℝ) : Measurable fun u => (tmat r q p b u).det := by
  have he : ∀ k l, Measurable fun u => tmat r q p b u k l := by
    intro k l
    simp only [tmat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun i _ =>
      ((tw_measurable hr hq hp).comp (dotL (b i)).continuous.measurable).mul_const _
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun k _ => he _ _).const_mul _

theorem cost_continuous (hr : 1 ≤ r) (hq : 1 ≤ q) (hp : 1 < p) (b : ι → κ → ℝ) :
    Continuous (cost r q p b) := by
  unfold cost
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((cf_continuous hr hq hp).comp (dotL (b i)).continuous).rpow_const
    fun _ => Or.inr (by linarith)

theorem cost_nonneg (hr : 1 ≤ r) (hq : 1 ≤ q) (b : ι → κ → ℝ) (u : κ → ℝ) :
    0 ≤ cost r q p b u :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (cf_nonneg hr hq _) _

theorem le_volume_lqBody [DecidableEq κ] (hr : 1 ≤ r) (hq : 1 ≤ q) (hp : 1 < p) (t : ℝ)
    (b : ι → κ → ℝ) :
    ∫⁻ u in {u | cost r q p b u ≤ t}, ENNReal.ofReal (tmat r q p b u).det ≤
      volume (lqBody q t b) := by
  have hmd := measurable_tmat_det hr hq hp b
  have hmr : MeasurableSet (reg b) := (isOpen_reg b).measurableSet
  have hmt : MeasurableSet {u | cost r q p b u ≤ t} :=
    (isClosed_le (cost_continuous hr hq hp b) continuous_const).measurableSet
  set A : Set (κ → ℝ) :=
    {u | cost r q p b u ≤ t} ∩ (reg b ∩ {u | (tmat r q p b u).det ≠ 0}) with hA
  have hmA : MeasurableSet A := hmt.inter (hmr.inter (hmd (measurableSet_singleton 0).compl))
  have h1 : ∫⁻ u in {u | cost r q p b u ≤ t}, ENNReal.ofReal (tmat r q p b u).det =
      ∫⁻ u in A, ENNReal.ofReal |(tmat r q p b u).det| := by
    rw [← lintegral_indicator hmt, ← lintegral_indicator hmA]
    refine lintegral_congr_ae ?_
    have : ∀ᵐ u, u ∈ reg b := by
      rw [ae_iff]; exact volume_reg_compl b
    filter_upwards [this] with u hu
    by_cases h : cost r q p b u ≤ t
    · rw [indicator_of_mem (show u ∈ {u | cost r q p b u ≤ t} from h)]
      by_cases hd : (tmat r q p b u).det = 0
      · rw [indicator_of_notMem (fun h' : u ∈ A => h'.2.2 hd), hd]; simp
      · rw [indicator_of_mem (show u ∈ A from ⟨h, hu, hd⟩),
          abs_of_nonneg (tmat_det_nonneg hr hq hp b u)]
    · rw [indicator_of_notMem (show u ∉ {u | cost r q p b u ≤ t} from h),
        indicator_of_notMem (fun h' : u ∈ A => h h'.1)]
  have h2 : volume (tmap r q p b '' A) = ∫⁻ u in A, ENNReal.ofReal |(tmat r q p b u).det| := by
    have := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hmA
      (fun u hu => (tmap_hasFDerivAt hr hq hp hu.2.1).hasFDerivWithinAt)
      ((tmap_injOn hr hq hp b).mono fun u hu => hu.2.2) (fun _ => 1)
    simpa [ContinuousLinearMap.det, LinearMap.det_toLin'] using this
  rw [h1, ← h2]
  refine measure_mono ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨fun i => cf r q p (u ⬝ᵥ b i), fun i => cf_nonneg hr hq _, hu.1, rfl⟩

theorem le_gam_mul_volume [DecidableEq κ] (hr : 1 ≤ r) (hq : 1 ≤ q) (hp : 1 < p)
    (b : ι → κ → ℝ) :
    ∫⁻ u, ENNReal.ofReal (Real.exp (-cost r q p b u)) * ENNReal.ofReal (tmat r q p b u).det ≤
      gam q (Fintype.card κ) * volume (lqBody q 1 b) := by
  have hmd := (measurable_tmat_det hr hq hp b).ennreal_ofReal
  have hch := cost_continuous hr hq hp b
  have hmS : MeasurableSet {z : (κ → ℝ) × ℝ | cost r q p b z.1 ≤ z.2} :=
    (isClosed_le (hch.comp continuous_fst) continuous_snd).measurableSet
  have hF : Measurable (Function.uncurry fun (u : κ → ℝ) (t : ℝ) =>
      {z : (κ → ℝ) × ℝ | cost r q p b z.1 ≤ z.2}.indicator
        (fun z => ENNReal.ofReal (Real.exp (-z.2)) * ENNReal.ofReal (tmat r q p b z.1).det)
          (u, t)) :=
    Measurable.indicator (f := fun z : (κ → ℝ) × ℝ =>
      ENNReal.ofReal (Real.exp (-z.2)) * ENNReal.ofReal (tmat r q p b z.1).det)
      ((by fun_prop : Measurable fun z : (κ → ℝ) × ℝ => ENNReal.ofReal (Real.exp (-z.2))).mul
        (hmd.comp measurable_fst)) hmS
  have h1 : ∀ u, ENNReal.ofReal (Real.exp (-cost r q p b u)) *
      ENNReal.ofReal (tmat r q p b u).det =
      ∫⁻ t in Ioi (0 : ℝ), {z : (κ → ℝ) × ℝ | cost r q p b z.1 ≤ z.2}.indicator
        (fun z => ENNReal.ofReal (Real.exp (-z.2)) * ENNReal.ofReal (tmat r q p b z.1).det)
          (u, t) := by
    intro u
    rw [restrict_Ioi_eq_restrict_Ici, ← lintegral_exp_Ici, ← lintegral_mul_const _ (by fun_prop),
      ← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    by_cases ht : cost r q p b u ≤ t
    · have ht0 : 0 ≤ t := (cost_nonneg hr hq b u).trans ht
      simp only [indicator, mem_Ici, ht, ht0, mem_ofPred_eq, ite_true]
    · simp only [indicator, mem_Ici, ht, mem_ofPred_eq, ite_false, ite_self]
  simp_rw [h1]
  rw [lintegral_lintegral_swap hF.aemeasurable, gam, ← lintegral_mul_const _ (by fun_prop)]
  refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun t ht => ?_)
  have ht' : 0 < t := ht
  have hmt : MeasurableSet {u | cost r q p b u ≤ t} :=
    (isClosed_le hch continuous_const).measurableSet
  have e : ∀ u : κ → ℝ, {z : (κ → ℝ) × ℝ | cost r q p b z.1 ≤ z.2}.indicator
        (fun z => ENNReal.ofReal (Real.exp (-z.2)) * ENNReal.ofReal (tmat r q p b z.1).det)
          (u, t) =
      {u | cost r q p b u ≤ t}.indicator
        (fun u => ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (tmat r q p b u).det) u := by
    intro u; rfl
  simp_rw [e]
  rw [lintegral_indicator hmt, lintegral_const_mul _ hmd]
  refine (mul_le_mul_right (le_volume_lqBody hr hq hp t b) _).trans (le_of_eq ?_)
  rw [lqBody_smul (by linarith) ht', Measure.addHaar_smul_of_nonneg _ (Real.rpow_nonneg ht'.le _),
    mul_assoc]
  simp

end LpProj
