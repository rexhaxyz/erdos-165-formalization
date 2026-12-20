import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

open Real MeasureTheory intervalIntegral Filter Topology SimpleGraph

namespace Erdos165

/-! ## Modul 1: Fungsi Shearer & Batas Bawah (Lemma 1) -/

noncomputable def shearerF (d : ℝ) : ℝ :=
  (d * Real.log d - d + 1) / (d - 1) ^ 2

lemma shearerF_ge_log_sub_one_div {d : ℝ} (hd : 1 < d) :
    (Real.log d - 1) / d ≤ shearerF d := by
  unfold shearerF
  have hd0 : 0 < d := by linarith
  have hd1 : d - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hd)
  have hsq : 0 < (d - 1) ^ 2 := sq_pos_of_ne_zero hd1
  rw [div_le_div_iff₀ hd0 hsq]
  have hlog_ge : 1 - 1 / d ≤ Real.log d := by
    have hinv_pos : 0 < d⁻¹ := inv_pos.mpr hd0
    have hexp : d⁻¹ ≤ Real.exp (d⁻¹ - 1) := by
      have := Real.add_one_le_exp (d⁻¹ - 1)
      linarith
    have hlog_mono := Real.log_le_log hinv_pos hexp
    rw [Real.log_inv, Real.log_exp] at hlog_mono
    rw [one_div]
    linarith
  have hmul : d - 1 ≤ d * Real.log d := by
    have := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hd0)
    field_simp [ne_of_gt hd0] at this
    linarith
  nlinarith

/-! ## Modul 2: Struktur ShearerLike & Langkah Induksi Analitik (Lemma 2.6) -/

structure ShearerLike (f : ℝ → ℝ) : Prop where
  anti  : AntitoneOn f (Set.Ici 0)
  conv  : ConvexOn ℝ (Set.Ici 0) f
  f_one : f 1 = 1 / 2
  diff  : ∀ d, 0 < d → d ≠ 1 → DifferentiableAt ℝ f d
  ode   : ∀ d, 0 < d → d ≠ 1 → (d + 1) * f d = 1 + (d - d ^ 2) * deriv f d

lemma dpp_eq {n d : ℝ} (hN : n - d - 1 ≠ 0) :
    d + (d - d ^ 2) / (n - d - 1) = (n * d - 2 * d ^ 2) / (n - d - 1) := by
  field_simp [hN]; ring

lemma ratio_le {n d M : ℝ} (hN : 0 < n - d - 1) (hM : 2 * M ≤ n * d - 2 * d ^ 2) :
    2 * M / (n - d - 1) ≤ (n * d - 2 * d ^ 2) / (n - d - 1) :=
  div_le_div_of_nonneg_right hM (le_of_lt hN)

lemma tangent {f : ℝ → ℝ} (hf : ShearerLike f) {d y : ℝ}
    (hd : 0 < d) (hd1 : d ≠ 1) (hy : 0 ≤ y) :
    f d + deriv f d * (y - d) ≤ f y := by
  let g : ℝ → ℝ := fun t => f (d + t * (y - d))
  have hinner : HasDerivAt (fun t : ℝ => d + t * (y - d)) (1 * (y - d)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - d)).const_add d
  have hcomp : HasDerivAt g (deriv f d * (y - d)) 0 := by
    have hf_deriv : HasDerivAt f (deriv f d) (d + 0 * (y - d)) := by
      simpa using (hf.diff d hd hd1).hasDerivAt
    have hc := hf_deriv.comp (0 : ℝ) hinner
    have heq_fn : (f ∘ fun t : ℝ => d + t * (y - d)) = g := rfl
    have heq_val : deriv f d * (1 * (y - d)) = deriv f d * (y - d) := by ring
    rwa [heq_fn, heq_val] at hc
  have htend : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (deriv f d * (y - d))) :=
    (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono 0 (fun _ ht => ne_of_gt ht))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope g 0 t ≤ f y - f d := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr (le_of_lt ht1)
    have hconv := hf.conv.2 (Set.mem_Ici.mpr (le_of_lt hd))
      (Set.mem_Ici.mpr hy) h1t (le_of_lt ht0) (by ring)
    have hcomb : (1 - t) • d + t • y = d + t * (y - d) := by
      simp only [smul_eq_mul]; ring
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
    rw [slope_def_field, sub_zero]
    dsimp [g]
    rw [zero_mul, add_zero, div_le_iff₀ ht0]
    linarith
  have hle : deriv f d * (y - d) ≤ f y - f d := by
    by_contra! hgt
    have hball := Metric.tendsto_nhds.mp htend
      ((deriv f d * (y - d) - (f y - f d)) / 2) (by linarith)
    rcases (hev.and hball).exists with ⟨t, ht1, ht2⟩
    rw [Real.dist_eq, abs_lt] at ht2
    linarith
  linarith

lemma case_one {f : ℝ → ℝ} (hf : ShearerLike f) {n M : ℝ}
    (hN : 0 < n - 1 - 1) (h0 : 0 ≤ 2 * M) (h1 : 2 * M ≤ n * 1 - 2 * 1 ^ 2) :
    n * f 1 ≤ 1 + (n - 1 - 1) * f (2 * M / (n - 1 - 1)) := by
  set x : ℝ := 2 * M / (n - 1 - 1)
  have hx0 : 0 ≤ x := div_nonneg h0 (le_of_lt hN)
  have hx1 : x ≤ 1 := by dsimp [x]; rw [div_le_one hN]; linarith
  have hanti : f 1 ≤ f x := hf.anti (Set.mem_Ici.mpr hx0) (Set.mem_Ici.mpr zero_le_one) hx1
  have hmul : (n - 1 - 1) * f 1 ≤ (n - 1 - 1) * f x :=
    mul_le_mul_of_nonneg_left hanti (le_of_lt hN)
  rw [hf.f_one] at hmul ⊢
  linarith

theorem lemma26 {f : ℝ → ℝ} (hf : ShearerLike f) {n d M : ℝ}
    (hd : 0 < d) (hN : 0 < n - d - 1) (h0 : 0 ≤ 2 * M)
    (h1 : 2 * M ≤ n * d - 2 * d ^ 2) :
    n * f d ≤ 1 + (n - d - 1) * f (2 * M / (n - d - 1)) := by
  by_cases hd1 : d = 1
  · subst hd1; exact case_one hf hN h0 h1
  · set N : ℝ := n - d - 1
    set x : ℝ := 2 * M / N
    set dpp : ℝ := (n * d - 2 * d ^ 2) / N
    have hx_nonneg : 0 ≤ x := div_nonneg h0 (le_of_lt hN)
    have hx_le_dpp : x ≤ dpp := by dsimp [x, dpp, N]; exact ratio_le hN h1
    have hdpp_nonneg : 0 ≤ dpp := le_trans hx_nonneg hx_le_dpp
    have h_anti : f dpp ≤ f x := hf.anti (Set.mem_Ici.mpr hx_nonneg) (Set.mem_Ici.mpr hdpp_nonneg) hx_le_dpp
    have h_tan : f d + deriv f d * (dpp - d) ≤ f dpp := tangent hf hd hd1 (Set.mem_Ici.mpr hdpp_nonneg)
    have h_dpp_sub : dpp - d = (d - d ^ 2) / N := by
      have heq := dpp_eq (ne_of_gt hN); dsimp [dpp, N]; linarith
    have h_comb : f d + deriv f d * ((d - d ^ 2) / N) ≤ f x := by
      rw [← h_dpp_sub]; exact le_trans h_tan h_anti
    have h_mul : N * (f d + deriv f d * ((d - d ^ 2) / N)) ≤ N * f x :=
      mul_le_mul_of_nonneg_left h_comb (le_of_lt hN)
    have h_lhs : N * (f d + deriv f d * ((d - d ^ 2) / N)) =
        N * f d + (d - d ^ 2) * deriv f d := by
      calc N * (f d + deriv f d * ((d - d ^ 2) / N))
          = N * f d + deriv f d * (N * ((d - d ^ 2) / N)) := by ring
        _ = N * f d + deriv f d * (d - d ^ 2) := by rw [mul_div_cancel₀ _ (ne_of_gt hN)]
        _ = N * f d + (d - d ^ 2) * deriv f d := by ring
    have h_ode := hf.ode d hd hd1
    have h_n : n = N + (d + 1) := by dsimp [N]; ring
    rw [h_n]
    nlinarith

/-! ## Modul 3: Fungsi Perspektif & Jensen (Lemma 2.2) -/

noncomputable def gP (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x = 0 then 0 else x * f (2 * y / x)

lemma gP_homog (f : ℝ → ℝ) {c x y : ℝ} (hc : 0 < c) :
    gP f (c * x) (c * y) = c * gP f x y := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  by_cases hx : x = 0
  · subst hx; simp [gP]
  · have hcx : c * x ≠ 0 := mul_ne_zero hc0 hx
    simp only [gP, hcx, hx, ↓reduceIte]
    have hdiv : 2 * (c * y) / (c * x) = 2 * y / x := by field_simp [hc0, hx]
    rw [hdiv]; ring

lemma mem_eq_zero_of_sum_eq_zero {ι : Type*} [DecidableEq ι] (t : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ t, 0 ≤ x i) (hsum : ∑ i ∈ t, x i = 0) :
    ∀ i ∈ t, x i = 0 := by
  induction t using Finset.induction_on with
  | empty => intro i hi; simp at hi
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum
    have ha0 : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hs_nonneg : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hs0 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hs_nonneg
    have hxa : x a = 0 := by linarith
    have hxs : ∑ i ∈ s, x i = 0 := by linarith
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hxa
    · exact ih hs_nonneg hxs i his

theorem perspective_jensen {ι : Type*} [DecidableEq ι] (t : Finset ι) (x y : ι → ℝ) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hx : ∀ i ∈ t, 0 ≤ x i) (hy : ∀ i ∈ t, 0 ≤ y i)
    (h0 : ∀ i ∈ t, x i = 0 → y i = 0) :
    gP f (∑ i ∈ t, x i) (∑ i ∈ t, y i) ≤ ∑ i ∈ t, gP f (x i) (y i) := by
  set X : ℝ := ∑ i ∈ t, x i
  set Y : ℝ := ∑ i ∈ t, y i
  have hX_nonneg : 0 ≤ X := Finset.sum_nonneg hx
  by_cases hX : X = 0
  · have hxi0 : ∀ i ∈ t, x i = 0 := mem_eq_zero_of_sum_eq_zero t x hx hX
    have hrhs : ∑ i ∈ t, gP f (x i) (y i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [gP, hxi0 i hi]
    rw [hrhs]; simp [gP, hX]
  · let t' : Finset ι := t.filter (fun i => x i ≠ 0)
    have hX_eq : ∑ i ∈ t', x i = X := by
      dsimp [t', X]; rw [Finset.sum_filter_of_ne]; intro i _ hne; exact hne
    have hY_eq : ∑ i ∈ t', y i = Y := by
      dsimp [t', Y]; rw [Finset.sum_filter_of_ne]; intro i hi hyne hxi0; exact hyne (h0 i hi hxi0)
    have hrhs_eq : ∑ i ∈ t', gP f (x i) (y i) = ∑ i ∈ t, gP f (x i) (y i) := by
      dsimp [t']; rw [Finset.sum_filter_of_ne]; intro i _ hgne hxi0; exact hgne (by simp [gP, hxi0])
    let w : ι → ℝ := fun i => x i / X
    let p : ι → ℝ := fun i => 2 * y i / x i
    have hw_nonneg : ∀ i ∈ t', 0 ≤ w i := fun i hi =>
      div_nonneg (hx i (Finset.mem_filter.mp hi).1) hX_nonneg
    have hw_sum : ∑ i ∈ t', w i = 1 := by
      dsimp [w]; rw [← Finset.sum_div, hX_eq, div_self hX]
    have hp_mem : ∀ i ∈ t', p i ∈ Set.Ici (0 : ℝ) := fun i hi =>
      div_nonneg (by linarith [hy i (Finset.mem_filter.mp hi).1]) (hx i (Finset.mem_filter.mp hi).1)
    have hwp_sum : ∑ i ∈ t', w i • p i = 2 * Y / X := by
      simp only [smul_eq_mul, w, p]
      have hterm : ∀ i ∈ t', (x i / X) * (2 * y i / x i) = (2 * y i) / X := fun i hi => by
        have hxi0 : x i ≠ 0 := (Finset.mem_filter.mp hi).2; field_simp [hX, hxi0]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum, hY_eq]
    have hjensen := hf.map_sum_le hw_nonneg hw_sum hp_mem
    rw [hwp_sum] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hX_nonneg
    have hmul_rhs : X * ∑ i ∈ t', w i • f (p i) = ∑ i ∈ t', gP f (x i) (y i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hxi0 : x i ≠ 0 := (Finset.mem_filter.mp hi).2
      simp only [smul_eq_mul, w, p, gP, hxi0, ↓reduceIte]
      field_simp [hX]
    rw [hmul_rhs, hrhs_eq] at hmul
    simp only [gP, hX, ↓reduceIte]
    exact hmul

theorem perspective_jensen_avg {ι : Type*} [DecidableEq ι] (t : Finset ι) (x y : ι → ℝ)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (ht : t.Nonempty)
    (hx : ∀ i ∈ t, 0 ≤ x i) (hy : ∀ i ∈ t, 0 ≤ y i)
    (h0 : ∀ i ∈ t, x i = 0 → y i = 0) :
    gP f ((∑ i ∈ t, x i) / (t.card : ℝ)) ((∑ i ∈ t, y i) / (t.card : ℝ)) ≤
      (∑ i ∈ t, gP f (x i) (y i)) / (t.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ht)
  have hinv_pos : 0 < (t.card : ℝ)⁻¹ := inv_pos.mpr hcard_pos
  have hhom : gP f ((∑ i ∈ t, x i) / (t.card : ℝ)) ((∑ i ∈ t, y i) / (t.card : ℝ)) =
      (t.card : ℝ)⁻¹ * gP f (∑ i ∈ t, x i) (∑ i ∈ t, y i) := by
    simp only [div_eq_inv_mul]; exact gP_homog f hinv_pos
  rw [hhom, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (perspective_jensen t x y hf hx hy h0) (le_of_lt hinv_pos)

/-! ## Modul 4: Instansiasi Analitik ShearerLike shearerFExt (Lemma 2.1) -/

noncomputable def shearerFExt (d : ℝ) : ℝ :=
  if d = 0 then 1
  else if d = 1 then 1 / 2
  else shearerF d

lemma shearerFExt_zero : shearerFExt 0 = 1 := by simp [shearerFExt]

lemma shearerFExt_one : shearerFExt 1 = 1 / 2 := by simp [shearerFExt]

lemma shearerFExt_eq_shearerF {d : ℝ} (hd0 : d ≠ 0) (hd1 : d ≠ 1) :
    shearerFExt d = shearerF d := by
  simp [shearerFExt, hd0, hd1]

noncomputable def shearerIntegrand (d s : ℝ) : ℝ :=
  (1 - s) / (1 + (d - 1) * s)

lemma shearerDenom_pos {d s : ℝ} (hd : 0 ≤ d) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < 1 + (d - 1) * s := by
  have h1 : 0 < 1 - s := by linarith
  have h2 : 0 ≤ d * s := mul_nonneg hd hs0
  linarith [show 1 + (d - 1) * s = (1 - s) + d * s by ring]

lemma shearerDenom_pos_of_pos {d s : ℝ} (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < 1 + (d - 1) * s := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · norm_num
  · have h1 : 0 ≤ 1 - s := by linarith
    have h2 : 0 < d * s := mul_pos hd hs_pos
    linarith [show 1 + (d - 1) * s = (1 - s) + d * s by ring]

lemma ae_ne_one : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by
  rw [ae_iff]; simp

lemma shearerFExt_integral_one :
    shearerFExt 1 = ∫ s in (0 : ℝ)..1, shearerIntegrand 1 s := by
  have hfn : shearerIntegrand 1 = fun s : ℝ => 1 - s := by
    ext s; dsimp [shearerIntegrand]; ring
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t - t * t / 2) (1 - s) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => t - t * t / 2) (1 - (1 * s + s * 1) / 2) s :=
      (hasDerivAt_id s).sub (((hasDerivAt_id s).mul (hasDerivAt_id s)).div_const 2)
    have h2 : 1 - (1 * s + s * 1) / 2 = 1 - s := by ring
    rwa [h2] at h1
  have hint : IntervalIntegrable (fun s : ℝ => 1 - s) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    intro s _
    exact (continuousAt_const.sub continuousAt_id).continuousWithinAt
  calc shearerFExt 1 = 1 / 2 := shearerFExt_one
    _ = (1 - 1 * 1 / 2) - (0 - 0 * 0 / 2) := by norm_num
    _ = ∫ s in (0 : ℝ)..1, (1 - s) :=
        (integral_eq_sub_of_hasDerivAt hderiv hint).symm
    _ = ∫ s in (0 : ℝ)..1, shearerIntegrand 1 s := by rw [← hfn]

theorem shearerFExt_eq_integral {d : ℝ} (hd : 0 ≤ d) :
    shearerFExt d = ∫ s in (0 : ℝ)..1, shearerIntegrand d s := by
  by_cases hd0 : d = 0
  · rw [hd0, shearerFExt_zero]
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 → shearerIntegrand 0 s = 1 := by
      filter_upwards [ae_ne_one] with s hs1 _
      dsimp [shearerIntegrand]
      have hne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
      calc (1 - s) / (1 + (0 - 1) * s) = (1 - s) / (1 - s) := by ring
        _ = 1 := div_self hne
    rw [intervalIntegral.integral_congr_ae hae]; simp
  · by_cases hd1 : d = 1
    · rw [hd1]; exact shearerFExt_integral_one
    · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
      have hdm1 : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
      rw [shearerFExt_eq_shearerF hd0 hd1, shearerF]
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt
            (fun t : ℝ => (d * Real.log (1 + (d - 1) * t) - (d - 1) * t) / (d - 1) ^ 2)
            (shearerIntegrand d s) s := by
        intro s hs
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
        have hden_pos : 0 < 1 + (d - 1) * s := shearerDenom_pos_of_pos hdpos hs.1 hs.2
        have hden_ne : 1 + (d - 1) * s ≠ 0 := ne_of_gt hden_pos
        have hlin : HasDerivAt (fun t : ℝ => 1 + (d - 1) * t) (d - 1) s := by
          simpa using ((hasDerivAt_id s).const_mul (d - 1)).const_add 1
        have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + (d - 1) * t))
            ((1 + (d - 1) * s)⁻¹ * (d - 1)) s :=
          HasDerivAt.comp s (Real.hasDerivAt_log hden_ne) hlin
        have hnum : HasDerivAt
            (fun t : ℝ => d * Real.log (1 + (d - 1) * t) - (d - 1) * t)
            (d * ((1 + (d - 1) * s)⁻¹ * (d - 1)) - (d - 1) * 1) s :=
          (hlog.const_mul d).sub ((hasDerivAt_id s).const_mul (d - 1))
        refine (hnum.div_const ((d - 1) ^ 2)).congr_deriv ?_
        dsimp [shearerIntegrand]
        field_simp [hdm1, hden_ne]
        ring
      have hint : IntervalIntegrable (shearerIntegrand d) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        intro s hs
        have hden_ne : 1 + (d - 1) * s ≠ 0 := ne_of_gt (shearerDenom_pos_of_pos hdpos hs.1 hs.2)
        exact ((continuousAt_const.sub continuousAt_id).div
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hden_ne).continuousWithinAt
      rw [integral_eq_sub_of_hasDerivAt hderiv hint]
      have h1 : (1 : ℝ) + (d - 1) * 1 = d := by ring
      have h0 : (1 : ℝ) + (d - 1) * 0 = 1 := by ring
      simp only [h1, h0, Real.log_one]; ring

lemma shearerIntegrand_intervalIntegrable {d : ℝ} (hd : 0 ≤ d) :
    IntervalIntegrable (shearerIntegrand d) volume 0 1 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · have hae : (fun _ : ℝ => (1 : ℝ)) =ᵐ[volume.restrict (Set.uIoc (0 : ℝ) 1)] shearerIntegrand 0 := by
      refine ae_restrict_of_ae ?_
      filter_upwards [ae_ne_one] with s hs1
      dsimp [shearerIntegrand]
      have hne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
      calc (1 : ℝ) = (1 - s) / (1 - s) := (div_self hne).symm
        _ = (1 - s) / (1 + (0 - 1) * s) := by ring
    exact intervalIntegrable_const.congr_ae hae
  · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    intro s hs
    have hden_ne : 1 + (d - 1) * s ≠ 0 := ne_of_gt (shearerDenom_pos_of_pos hdpos hs.1 hs.2)
    exact ((continuousAt_const.sub continuousAt_id).div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hden_ne).continuousWithinAt

lemma shearerFExt_antitone : AntitoneOn shearerFExt (Set.Ici 0) := by
  intro d₁ hd₁ d₂ hd₂ hd12
  rw [shearerFExt_eq_integral hd₁, shearerFExt_eq_integral hd₂,
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  refine MeasureTheory.integral_mono_ae
    (shearerIntegrand_intervalIntegrable hd₂).1 (shearerIntegrand_intervalIntegrable hd₁).1 ?_
  have hmem : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) 1), s ∈ Set.Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  have hne1 : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) 1), s ≠ 1 :=
    ae_restrict_of_ae ae_ne_one
  filter_upwards [hmem, hne1] with s hs hs1
  have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hs1
  dsimp [shearerIntegrand]
  have hden1 : 0 < 1 + (d₁ - 1) * s := shearerDenom_pos hd₁ (le_of_lt hs.1) hs_lt
  have hnum : 0 ≤ 1 - s := sub_nonneg.mpr (le_of_lt hs_lt)
  refine div_le_div_of_nonneg_left hnum hden1 ?_
  nlinarith [hs.1]

lemma shearerIntegrand_convex_ptwise {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {d₁ d₂ a b : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    shearerIntegrand (a * d₁ + b * d₂) s ≤
      a * shearerIntegrand d₁ s + b * shearerIntegrand d₂ s := by
  dsimp [shearerIntegrand]
  set D1 : ℝ := 1 + (d₁ - 1) * s
  set D2 : ℝ := 1 + (d₂ - 1) * s
  set DC : ℝ := 1 + (a * d₁ + b * d₂ - 1) * s
  have hd_comb : 0 ≤ a * d₁ + b * d₂ := add_nonneg (mul_nonneg ha hd₁) (mul_nonneg hb hd₂)
  have hden1 : 0 < D1 := shearerDenom_pos hd₁ (le_of_lt hs0) hs1
  have hden2 : 0 < D2 := shearerDenom_pos hd₂ (le_of_lt hs0) hs1
  have hdenC : 0 < DC := shearerDenom_pos hd_comb (le_of_lt hs0) hs1
  have hnum : 0 < 1 - s := by linarith
  have hlin_den : DC = a * D1 + b * D2 := by
    dsimp [DC, D1, D2]
    calc 1 + (a * d₁ + b * d₂ - 1) * s
        = (a + b) + (a * d₁ + b * d₂ - (a + b)) * s := by rw [hab]
      _ = a * (1 + (d₁ - 1) * s) + b * (1 + (d₂ - 1) * s) := by ring
  rw [div_le_iff₀ hdenC, hlin_den]
  have hprod : 0 < D1 * D2 := mul_pos hden1 hden2
  rw [← mul_le_mul_iff_of_pos_right hprod]
  have h1 : D1 ≠ 0 := ne_of_gt hden1
  have h2 : D2 ≠ 0 := ne_of_gt hden2
  have ht1 : a * ((1 - s) / D1) * (D1 * D2) = (1 - s) * a * D2 := by
    calc a * ((1 - s) / D1) * (D1 * D2) = a * (1 - s) * (((1 : ℝ) / D1) * D1) * D2 := by ring
      _ = a * (1 - s) * 1 * D2 := by rw [one_div_mul_cancel h1]
      _ = (1 - s) * a * D2 := by ring
  have ht2 : b * ((1 - s) / D2) * (D1 * D2) = (1 - s) * b * D1 := by
    calc b * ((1 - s) / D2) * (D1 * D2) = b * (1 - s) * (((1 : ℝ) / D2) * D2) * D1 := by ring
      _ = b * (1 - s) * 1 * D1 := by rw [one_div_mul_cancel h2]
      _ = (1 - s) * b * D1 := by ring
  have hrhs : (a * ((1 - s) / D1) + b * ((1 - s) / D2)) * (a * D1 + b * D2) * (D1 * D2) =
      (1 - s) * (a * D2 + b * D1) * (a * D1 + b * D2) := by
    calc (a * ((1 - s) / D1) + b * ((1 - s) / D2)) * (a * D1 + b * D2) * (D1 * D2)
        = (a * ((1 - s) / D1) * (D1 * D2) + b * ((1 - s) / D2) * (D1 * D2)) * (a * D1 + b * D2) := by ring
      _ = ((1 - s) * a * D2 + (1 - s) * b * D1) * (a * D1 + b * D2) := by rw [ht1, ht2]
      _ = (1 - s) * (a * D2 + b * D1) * (a * D1 + b * D2) := by ring
  rw [hrhs]
  have hpoly : (a * D2 + b * D1) * (a * D1 + b * D2) - D1 * D2 =
      ((a + b) ^ 2 - 1) * D1 * D2 + a * b * (d₁ - d₂) ^ 2 * s ^ 2 := by
    dsimp [D1, D2]; ring
  rw [hab] at hpoly
  have hdiff : 0 ≤ a * b * (d₁ - d₂) ^ 2 * s ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (d₁ - d₂))) (sq_nonneg s)
  have hge : D1 * D2 ≤ (a * D2 + b * D1) * (a * D1 + b * D2) := by linarith
  nlinarith

lemma shearerFExt_convex : ConvexOn ℝ (Set.Ici 0) shearerFExt := by
  refine ⟨convex_Ici 0, fun d₁ hd₁ d₂ hd₂ a b ha hb hab => ?_⟩
  have hd_comb : 0 ≤ a * d₁ + b * d₂ := add_nonneg (mul_nonneg ha hd₁) (mul_nonneg hb hd₂)
  simp only [smul_eq_mul]
  rw [shearerFExt_eq_integral hd_comb, shearerFExt_eq_integral hd₁, shearerFExt_eq_integral hd₂]
  have hint1 := (shearerIntegrand_intervalIntegrable hd₁).const_mul a
  have hint2 := (shearerIntegrand_intervalIntegrable hd₂).const_mul b
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  refine MeasureTheory.integral_mono_ae
    (shearerIntegrand_intervalIntegrable hd_comb).1 (hint1.add hint2).1 ?_
  have hmem : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) 1), s ∈ Set.Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  have hne1 : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) 1), s ≠ 1 :=
    ae_restrict_of_ae ae_ne_one
  filter_upwards [hmem, hne1] with s hs hs1
  exact shearerIntegrand_convex_ptwise hs.1 (lt_of_le_of_ne hs.2 hs1) hd₁ hd₂ ha hb hab

lemma shearerFExt_differentiableAt {d : ℝ} (hd0 : 0 < d) (hd1 : d ≠ 1) :
    DifferentiableAt ℝ shearerFExt d := by
  have hd_ne0 : d ≠ 0 := ne_of_gt hd0
  have hdm1 : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
  have hopen : IsOpen ({(0 : ℝ), 1}ᶜ) := (isClosed_singleton.union isClosed_singleton).isOpen_compl
  have hev : shearerFExt =ᶠ[𝓝 d] shearerF := by
    filter_upwards [hopen.mem_nhds (by simp [hd_ne0, hd1])] with t ht
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    exact shearerFExt_eq_shearerF ht.1 ht.2
  rw [hev.differentiableAt_iff]
  unfold shearerF
  have hnum : DifferentiableAt ℝ (fun t : ℝ => t * Real.log t - t + 1) d :=
    ((differentiableAt_id.mul (Real.differentiableAt_log hd_ne0)).sub differentiableAt_id).add
      (differentiableAt_const 1)
  have hden : DifferentiableAt ℝ (fun t : ℝ => (t - 1) ^ 2) d :=
    (differentiableAt_id.sub (differentiableAt_const 1)).pow 2
  exact hnum.div hden (sq_pos_of_ne_zero hdm1).ne'

lemma shearerFExt_ode {d : ℝ} (hd0 : 0 < d) (hd1 : d ≠ 1) :
    (d + 1) * shearerFExt d = 1 + (d - d ^ 2) * deriv shearerFExt d := by
  have hd_ne0 : d ≠ 0 := ne_of_gt hd0
  have hdm1 : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
  have hopen : IsOpen ({(0 : ℝ), 1}ᶜ) := (isClosed_singleton.union isClosed_singleton).isOpen_compl
  have hev : shearerFExt =ᶠ[𝓝 d] shearerF := by
    filter_upwards [hopen.mem_nhds (by simp [hd_ne0, hd1])] with t ht
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    exact shearerFExt_eq_shearerF ht.1 ht.2
  rw [shearerFExt_eq_shearerF hd_ne0 hd1, hev.deriv_eq]
  have hlog : HasDerivAt Real.log d⁻¹ d := Real.hasDerivAt_log hd_ne0
  have hnum : HasDerivAt (fun t : ℝ => t * Real.log t - t + 1)
      (1 * Real.log d + d * d⁻¹ - 1 + 0) d := by
    simpa using (((hasDerivAt_id d).mul hlog).sub (hasDerivAt_id d)).add_const 1
  have hden : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) ((2 : ℕ) * (d - 1) ^ (2 - 1) * 1) d :=
    ((hasDerivAt_id d).sub_const 1).pow 2
  have hquot : HasDerivAt shearerF
      (((1 * Real.log d + d * d⁻¹ - 1 + 0) * (d - 1) ^ 2 -
        (d * Real.log d - d + 1) * ((2 : ℕ) * (d - 1) ^ (2 - 1) * 1)) / ((d - 1) ^ 2) ^ 2) d :=
    hnum.div hden (sq_pos_of_ne_zero hdm1).ne'
  rw [hquot.deriv]
  unfold shearerF
  field_simp [hd_ne0, hdm1]
  ring

theorem shearerFExt_is_ShearerLike : ShearerLike shearerFExt where
  anti  := shearerFExt_antitone
  conv  := shearerFExt_convex
  f_one := shearerFExt_one
  diff  := fun _ hd0 hd1 => shearerFExt_differentiableAt hd0 hd1
  ode   := fun _ hd0 hd1 => shearerFExt_ode hd0 hd1

/-! ## Modul 5: Penghapusan Ketetanggaan Tertutup (Lemma 2.4') -/

section GraphAssembly
set_option linter.unusedSectionVars false


variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def nbIn (S : Finset V) (a : V) : ℕ :=
  (S.filter (G.Adj a)).card

def twoE (S : Finset V) : ℕ :=
  ∑ a ∈ S, nbIn G S a

def NS (S : Finset V) (v : V) : Finset V :=
  S.filter (G.Adj v)

def WS (S : Finset V) (v : V) : Finset V :=
  S \ insert v (NS G S v)

lemma mem_WS_iff {S : Finset V} {v x : V} :
    x ∈ WS G S v ↔ x ∈ S ∧ x ≠ v ∧ ¬ G.Adj v x := by
  simp only [WS, NS, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter]
  tauto

lemma disjoint_NS_WS (S : Finset V) (v : V) : Disjoint (NS G S v) (WS G S v) := by
  rw [Finset.disjoint_left]
  intro x hx hxW
  rw [mem_WS_iff] at hxW
  exact hxW.2.2 (Finset.mem_filter.mp hx).2

lemma v_not_mem_NS_union_WS (S : Finset V) (v : V) :
    v ∉ NS G S v ∪ WS G S v := by
  simp [NS, WS]

lemma S_eq_insert_NS_union_WS {S : Finset V} {v : V} (hv : v ∈ S) :
    S = insert v (NS G S v ∪ WS G S v) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_union, NS, WS, Finset.mem_filter, Finset.mem_sdiff]
  by_cases hxv : x = v
  · subst hxv; simp [hv]
  · tauto

lemma no_edge_in_NS (hG : G.CliqueFree 3) {S : Finset V} {v a b : V}
    (ha : a ∈ NS G S v) (hb : b ∈ NS G S v) : ¬ G.Adj a b := by
  intro hab
  simp only [NS, Finset.mem_filter] at ha hb
  have hva : v ≠ a := G.ne_of_adj ha.2
  have hvb : v ≠ b := G.ne_of_adj hb.2
  have hne : a ≠ b := G.ne_of_adj hab
  have hav : G.Adj a v := by rw [G.adj_comm]; exact ha.2
  have hbv : G.Adj b v := by rw [G.adj_comm]; exact hb.2
  have hba : G.Adj b a := by rw [G.adj_comm]; exact hab
  have hcard : ({v, a, b} : Finset V).card = 3 := by simp [hva, hvb, hne]
  have hclique : G.IsClique ({v, a, b} : Finset V) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact ha.2
    · exact hb.2
    · exact hav
    · exact (hxy rfl).elim
    · exact hab
    · exact hbv
    · exact hba
    · exact (hxy rfl).elim
  exact hG {v, a, b} ⟨hclique, hcard⟩

lemma nbIn_NS (hG : G.CliqueFree 3) {S : Finset V} {v u : V}
    (hv : v ∈ S) (hu : u ∈ NS G S v) :
    nbIn G S u = 1 + nbIn G (WS G S v) u := by
  unfold nbIn
  have hvu : G.Adj v u := (Finset.mem_filter.mp hu).2
  have hu_adj : G.Adj u v := by rw [G.adj_comm]; exact hvu
  have hv_not_W : v ∉ (WS G S v).filter (G.Adj u) := by simp [WS]
  have hfilt : S.filter (G.Adj u) = insert v ((WS G S v).filter (G.Adj u)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, mem_WS_iff]
    constructor
    · rintro ⟨hxS, hux⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr ⟨⟨hxS, hxv, fun hvx => no_edge_in_NS G hG hu (Finset.mem_filter.mpr ⟨hxS, hvx⟩) hux⟩, hux⟩
    · rintro (rfl | ⟨⟨hxS, _⟩, hux⟩)
      · exact ⟨hv, hu_adj⟩
      · exact ⟨hxS, hux⟩
  rw [hfilt, Finset.card_insert_of_notMem hv_not_W]
  omega

lemma nbIn_WS {S : Finset V} {v w : V} (hw : w ∈ WS G S v) :
    nbIn G S w = nbIn G (NS G S v) w + nbIn G (WS G S v) w := by
  unfold nbIn
  rw [mem_WS_iff] at hw
  have hw_not_adj : ¬ G.Adj w v := by rw [G.adj_comm]; exact hw.2.2
  have hdisj : Disjoint ((NS G S v).filter (G.Adj w)) ((WS G S v).filter (G.Adj w)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp (disjoint_NS_WS G S v)
      (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx2).1
  have hfilt : S.filter (G.Adj w) =
      (NS G S v).filter (G.Adj w) ∪ (WS G S v).filter (G.Adj w) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, NS, mem_WS_iff]
    constructor
    · rintro ⟨hxS, hwx⟩
      have hxv : x ≠ v := fun h => hw_not_adj (h ▸ hwx)
      by_cases hvx : G.Adj v x
      · exact Or.inl ⟨⟨hxS, hvx⟩, hwx⟩
      · exact Or.inr ⟨⟨hxS, hxv, hvx⟩, hwx⟩
    · rintro (⟨⟨hxS, _⟩, hwx⟩ | ⟨⟨hxS, _⟩, hwx⟩) <;> exact ⟨hxS, hwx⟩
  rw [hfilt, Finset.card_union_of_disjoint hdisj]

lemma sum_nbIn_NS_WS (S : Finset V) (v : V) :
    ∑ u ∈ NS G S v, nbIn G (WS G S v) u =
      ∑ w ∈ WS G S v, nbIn G (NS G S v) w := by
  simp only [nbIn, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
  simp only [G.adj_comm]

theorem twoE_remove (hG : G.CliqueFree 3) {S : Finset V} {v : V} (hv : v ∈ S) :
    twoE G (WS G S v) + 2 * ∑ u ∈ NS G S v, nbIn G S u = twoE G S := by
  have hpart : twoE G S =
      nbIn G S v + (∑ u ∈ NS G S v, nbIn G S u) + (∑ w ∈ WS G S v, nbIn G S w) := by
    unfold twoE
    nth_rw 1 [S_eq_insert_NS_union_WS G hv]
    rw [Finset.sum_insert (v_not_mem_NS_union_WS G S v),
        Finset.sum_union (disjoint_NS_WS G S v), ← add_assoc]
  have hv_card : nbIn G S v = (NS G S v).card := rfl
  have hsum_N : ∑ u ∈ NS G S v, nbIn G S u =
      (NS G S v).card + ∑ u ∈ NS G S v, nbIn G (WS G S v) u := by
    calc ∑ u ∈ NS G S v, nbIn G S u
        = ∑ u ∈ NS G S v, (1 + nbIn G (WS G S v) u) :=
          Finset.sum_congr rfl fun u hu => nbIn_NS G hG hv hu
      _ = (∑ _u ∈ NS G S v, 1) + ∑ u ∈ NS G S v, nbIn G (WS G S v) u :=
          Finset.sum_add_distrib
      _ = (NS G S v).card + ∑ u ∈ NS G S v, nbIn G (WS G S v) u := by simp
  have hsum_W : ∑ w ∈ WS G S v, nbIn G S w =
      (∑ w ∈ WS G S v, nbIn G (NS G S v) w) + twoE G (WS G S v) := by
    calc ∑ w ∈ WS G S v, nbIn G S w
        = ∑ w ∈ WS G S v, (nbIn G (NS G S v) w + nbIn G (WS G S v) w) :=
          Finset.sum_congr rfl fun w hw => nbIn_WS G hw
      _ = (∑ w ∈ WS G S v, nbIn G (NS G S v) w) + twoE G (WS G S v) :=
          Finset.sum_add_distrib
  have hcomm := sum_nbIn_NS_WS G S v
  generalize twoE G (WS G S v) = A at hsum_W ⊢
  generalize ∑ u ∈ NS G S v, nbIn G S u = B at hpart hsum_N ⊢
  generalize twoE G S = C at hpart ⊢
  generalize nbIn G S v = D at hpart hv_card
  generalize (NS G S v).card = E at hv_card hsum_N
  generalize ∑ u ∈ NS G S v, nbIn G (WS G S v) u = F at hsum_N hcomm
  generalize ∑ w ∈ WS G S v, nbIn G (NS G S v) w = Gsum at hsum_W hcomm
  generalize ∑ w ∈ WS G S v, nbIn G S w = H at hpart hsum_W
  omega
/-! ## Modul 6: Perakitan Utama Teorema Shearer (1983) -/

lemma v_notMem_NS (S : Finset V) (v : V) : v ∉ NS G S v :=
  fun h => G.irrefl (Finset.mem_filter.1 h).2

lemma WS_ssubset {S : Finset V} {v : V} (hv : v ∈ S) : WS G S v ⊂ S := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun h => ?_⟩
  have : v ∈ WS G S v := by rw [h]; exact hv
  exact ((mem_WS_iff G).1 this).2.1 rfl

lemma card_WS {S : Finset V} {v : V} (hv : v ∈ S) :
    (WS G S v).card + nbIn G S v + 1 = S.card := by
  have hsub : insert v (NS G S v) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hv
    · exact (Finset.mem_filter.1 hx).1
  have h1 : (WS G S v).card + (insert v (NS G S v)).card = S.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have h2 : (insert v (NS G S v)).card = (NS G S v).card + 1 :=
    Finset.card_insert_of_notMem (v_notMem_NS G S v)
  have h3 : nbIn G S v = (NS G S v).card := rfl
  omega

lemma sum_card_WS_nat (S : Finset V) :
    ∑ v ∈ S, (WS G S v).card + twoE G S + S.card = S.card * S.card := by
  have h : ∑ v ∈ S, ((WS G S v).card + nbIn G S v + 1) = ∑ v ∈ S, S.card :=
    Finset.sum_congr rfl (fun v hv => card_WS G hv)
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h
  unfold twoE
  omega

lemma sum_card_WS_real (S : Finset V) :
    ∑ v ∈ S, ((WS G S v).card : ℝ)
      = (S.card : ℝ) * S.card - S.card - (twoE G S : ℝ) := by
  have h := sum_card_WS_nat G S
  have h' : ((∑ v ∈ S, (WS G S v).card : ℕ) : ℝ) + (twoE G S : ℝ) + (S.card : ℝ)
      = (S.card : ℝ) * S.card := by exact_mod_cast h
  push_cast at h'
  linarith

lemma sum_nbIn_nbr (S : Finset V) :
    ∑ v ∈ S, ∑ u ∈ NS G S v, nbIn G S u = ∑ u ∈ S, (nbIn G S u) ^ 2 := by
  have h1 : ∀ v ∈ S, ∑ u ∈ NS G S v, nbIn G S u
      = ∑ u ∈ S, if G.Adj v u then nbIn G S u else 0 := by
    intro v _
    simp only [NS]
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have h2 : ∑ v ∈ S, (if G.Adj v u then nbIn G S u else 0)
      = (S.filter (fun v => G.Adj v u)).card * nbIn G S u := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have h3 : S.filter (fun v => G.Adj v u) = S.filter (G.Adj u) := by
    ext v; simp [SimpleGraph.adj_comm]
  rw [h2, h3]
  have h4 : (S.filter (G.Adj u)).card = nbIn G S u := rfl
  rw [h4]; ring

lemma sum_twoE_WS (hG : G.CliqueFree 3) (S : Finset V) :
    ∑ v ∈ S, (twoE G (WS G S v) : ℝ)
      = (S.card : ℝ) * (twoE G S : ℝ) - 2 * ∑ u ∈ S, ((nbIn G S u : ℝ)) ^ 2 := by
  have h : ∀ v ∈ S, (twoE G (WS G S v) : ℝ)
      = (twoE G S : ℝ) - 2 * ∑ u ∈ NS G S v, (nbIn G S u : ℝ) := by
    intro v hv
    have h0 := twoE_remove G hG hv
    have h' : (twoE G (WS G S v) : ℝ) + 2 * ∑ u ∈ NS G S v, (nbIn G S u : ℝ)
        = (twoE G S : ℝ) := by exact_mod_cast h0
    linarith
  have key : ∑ v ∈ S, ∑ u ∈ NS G S v, (nbIn G S u : ℝ)
      = ∑ u ∈ S, ((nbIn G S u : ℝ)) ^ 2 := by
    have := sum_nbIn_nbr G S
    exact_mod_cast this
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, key]

lemma cs_degrees (S : Finset V) :
    ((twoE G S : ℕ) : ℝ) ^ 2 ≤ (S.card : ℝ) * ∑ v ∈ S, ((nbIn G S v : ℝ)) ^ 2 := by
  let d : V → ℝ := fun v => (nbIn G S v : ℝ)
  have h0 : (0 : ℝ) ≤ ∑ u ∈ S, ∑ v ∈ S, (d u - d v) ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
  have h1 : ∑ u ∈ S, ∑ v ∈ S, (d u - d v) ^ 2 =
      2 * (S.card : ℝ) * ∑ v ∈ S, (d v) ^ 2 - 2 * (∑ v ∈ S, d v) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have e : ((twoE G S : ℕ) : ℝ) = ∑ v ∈ S, d v := by
    simp [twoE, d, Nat.cast_sum]
  rw [e]
  linarith

def IndepOn (I : Finset V) : Prop := ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b

open Classical in
noncomputable def alphaIn (S : Finset V) : ℕ :=
  (S.powerset.filter (fun I => IndepOn G I)).sup Finset.card

lemma le_alphaIn {S I : Finset V} (hI : I ⊆ S) (h : IndepOn G I) :
    I.card ≤ alphaIn G S := by
  classical
  unfold alphaIn
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hI, h⟩)

lemma exists_alphaIn (S : Finset V) :
    ∃ I ⊆ S, IndepOn G I ∧ I.card = alphaIn G S := by
  classical
  unfold alphaIn
  have hne : (S.powerset.filter (fun I => IndepOn G I)).Nonempty :=
    ⟨∅, Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.empty_subset _), fun a ha => by simp at ha⟩⟩
  obtain ⟨I, hI, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  obtain ⟨hsub, hind⟩ := Finset.mem_filter.1 hI
  exact ⟨I, Finset.mem_powerset.1 hsub, hind, hmax.symm⟩

lemma alphaIn_le_card (S : Finset V) : alphaIn G S ≤ S.card := by
  obtain ⟨I, hsub, _, hcard⟩ := exists_alphaIn G S
  rw [← hcard]; exact Finset.card_le_card hsub

lemma indep_singleton (v : V) : IndepOn G ({v} : Finset V) := by
  intro a ha b hb hab
  rw [Finset.mem_singleton] at ha hb
  subst ha; subst hb
  exact G.irrefl hab

lemma indep_of_twoE_zero {S : Finset V} (h : twoE G S = 0) : IndepOn G S := by
  intro a ha b hb hab
  have h0 : ∀ v ∈ S, nbIn G S v = 0 := Finset.sum_eq_zero_iff.1 h
  have hc : (S.filter (G.Adj a)).card = 0 := h0 a ha
  have hb' : b ∈ S.filter (G.Adj a) := Finset.mem_filter.2 ⟨hb, hab⟩
  rw [Finset.card_eq_zero] at hc
  rw [hc] at hb'; simp at hb'

lemma NS_indep (hG : G.CliqueFree 3) (S : Finset V) (v : V) :
    IndepOn G (NS G S v) := by
  intro a ha b hb hab
  have hva : G.Adj v a := (Finset.mem_filter.1 ha).2
  have hvb : G.Adj v b := (Finset.mem_filter.1 hb).2
  apply hG {v, a, b}
  rw [SimpleGraph.is3Clique_triple_iff]
  exact ⟨hva, hvb, hab⟩

lemma nbIn_le_alphaIn (hG : G.CliqueFree 3) (S : Finset V) (v : V) :
    nbIn G S v ≤ alphaIn G S :=
  le_alphaIn G (Finset.filter_subset _ _) (NS_indep G hG S v)

lemma greedy_step {S : Finset V} {v : V} (hv : v ∈ S) :
    1 + alphaIn G (WS G S v) ≤ alphaIn G S := by
  obtain ⟨I, hIsub, hIind, hIcard⟩ := exists_alphaIn G (WS G S v)
  have hvI : v ∉ I := fun h => ((mem_WS_iff G).1 (hIsub h)).2.1 rfl
  have hJsub : insert v I ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hv
    · exact ((mem_WS_iff G).1 (hIsub hx)).1
  have hJind : IndepOn G (insert v I) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with rfl | ha' <;>
    rcases Finset.mem_insert.1 hb with rfl | hb'
    · exact G.irrefl hab
    · exact ((mem_WS_iff G).1 (hIsub hb')).2.2 hab
    · exact ((mem_WS_iff G).1 (hIsub ha')).2.2 hab.symm
    · exact hIind a ha' b hb' hab
  have h := le_alphaIn G hJsub hJind
  rw [Finset.card_insert_of_notMem hvI] at h
  omega

lemma pair_adj {S : Finset V} (h : ∀ v ∈ S, WS G S v = ∅) :
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b := by
  intro a ha b hb hab
  by_contra hna
  have hmem : b ∈ WS G S a := (mem_WS_iff G).2 ⟨hb, hab.symm, hna⟩
  rw [h a ha] at hmem
  simp at hmem

lemma clique_small (hG : G.CliqueFree 3) {S : Finset V}
    (h : ∀ v ∈ S, WS G S v = ∅) : S.card ≤ 2 := by
  by_contra hlt
  have hlt' : 2 < S.card := Nat.lt_of_not_ge hlt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hlt'
  apply hG {a, b, c}
  rw [SimpleGraph.is3Clique_triple_iff]
  exact ⟨pair_adj G h a ha b hb hab, pair_adj G h a ha c hc hac,
         pair_adj G h b hb c hc hbc⟩

lemma caseB {f : ℝ → ℝ} (h0 : f 0 ≤ 1) {S : Finset V} (hT : twoE G S = 0) :
    gP f S.card ((twoE G S : ℝ) / 2) ≤ (alphaIn G S : ℝ) := by
  have hα : alphaIn G S = S.card :=
    le_antisymm (alphaIn_le_card G S) (le_alphaIn G (Finset.Subset.refl _) (indep_of_twoE_zero G hT))
  rw [hT, hα]
  by_cases hn : (S.card : ℝ) = 0
  · simp [gP, hn]
  · have hn' : 0 < (S.card : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn)
    simp only [gP, hn, ↓reduceIte]
    simp only [Nat.cast_zero, mul_zero, zero_div]
    nlinarith

lemma caseC {f : ℝ → ℝ} (hf : ShearerLike f) (hG : G.CliqueFree 3) {S : Finset V}
    (hne : S.Nonempty) (hT : twoE G S ≠ 0) (h : ∀ v ∈ S, WS G S v = ∅) :
    gP f S.card ((twoE G S : ℝ) / 2) ≤ (alphaIn G S : ℝ) := by
  have hc := clique_small G hG h
  have hsum := sum_card_WS_nat G S
  have hz : ∑ v ∈ S, (WS G S v).card = 0 :=
    Finset.sum_eq_zero (fun v hv => by simp [h v hv])
  rw [hz] at hsum
  have hpos : 1 ≤ S.card := hne.card_pos
  have hcard : S.card = 2 ∧ twoE G S = 2 := by
    rcases (by omega : S.card = 1 ∨ S.card = 2) with h1 | h1
    · exfalso; rw [h1] at hsum; omega
    · refine ⟨h1, ?_⟩; rw [h1] at hsum; omega
  obtain ⟨hc2, hT2⟩ := hcard
  have hα : 1 ≤ alphaIn G S := by
    obtain ⟨v, hv⟩ := hne
    have := le_alphaIn G (I := {v}) (Finset.singleton_subset_iff.2 hv) (indep_singleton G v)
    simpa using this
  have hα' : (1 : ℝ) ≤ alphaIn G S := by exact_mod_cast hα
  rw [hT2, hc2]
  simp only [gP, Nat.cast_ofNat, two_ne_zero, ↓reduceIte]
  norm_num [hf.f_one]
  linarith

lemma assemble_real {f : ℝ → ℝ} (hf : ShearerLike f)
    {n T D2 X Y B α : ℝ}
    (hn : 0 < n) (hT : 0 < T)
    (hX : X = n * n - n - T) (hXpos : 0 < X)
    (hY : Y = (n * T - 2 * D2) / 2) (hY0 : 0 ≤ Y)
    (hcs : T ^ 2 ≤ n * D2)
    (hJ : gP f (X / n) (Y / n) ≤ B / n)
    (hB : n + B ≤ n * α) :
    gP f n (T / 2) ≤ α := by
  have hXn : 0 < X / n := div_pos hXpos hn
  have hxbar : X / n = n - T / n - 1 := by
    rw [hX]; field_simp; ring
  have hd : 0 < T / n := div_pos hT hn
  have hN : 0 < n - T / n - 1 := hxbar ▸ hXn
  have h0 : 0 ≤ 2 * (Y / n) := by
    have := div_nonneg hY0 hn.le; linarith
  have h1 : 2 * (Y / n) ≤ n * (T / n) - 2 * (T / n) ^ 2 := by
    rw [hY]
    have e : n * (T / n) - 2 * (T / n) ^ 2 - 2 * (((n * T - 2 * D2) / 2) / n)
        = 2 * (n * D2 - T ^ 2) / n ^ 2 := by
      field_simp; ring
    have h2 : 0 ≤ 2 * (n * D2 - T ^ 2) / n ^ 2 :=
      div_nonneg (by nlinarith) (sq_nonneg n)
    linarith
  have key := lemma26 hf hd hN h0 h1
  have hg : gP f (X / n) (Y / n)
  = (n - T / n - 1) * f (2 * (Y / n) / (n - T / n - 1)) := by
    have hne : X / n ≠ 0 := ne_of_gt hXn
    simp only [gP, hne, ↓reduceIte]
    rw [hxbar]


  have hL : gP f n (T / 2) = n * f (T / n) := by
    simp only [gP, hn.ne', ↓reduceIte]
    have e : 2 * (T / 2) / n = T / n := by ring
    rw [e]
  rw [hL]
  have h4 : n * f (T / n) ≤ 1 + B / n := by linarith [key, hg, hJ]
  have h5 : B / n ≤ α - 1 := by
    rw [div_le_iff₀ hn]; nlinarith [hB]
  linarith

theorem shearer_main {f : ℝ → ℝ} (hf : ShearerLike f) (h0 : f 0 ≤ 1)
    (hG : G.CliqueFree 3) :
    ∀ S : Finset V, gP f S.card ((twoE G S : ℝ) / 2) ≤ (alphaIn G S : ℝ) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [gP]
  by_cases hT : twoE G S = 0
  · exact caseB G h0 hT
  by_cases hW : ∀ v ∈ S, WS G S v = ∅
  · exact caseC G hf hG hne hT hW
  have hW' : ∃ v ∈ S, (WS G S v).Nonempty := by
    by_contra hall
    exact hW fun v hv => Finset.not_nonempty_iff_eq_empty.1 fun hne' => hall ⟨v, hv, hne'⟩
  obtain ⟨v₀, hv₀, hne₀⟩ := hW'
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have hTpos : (0 : ℝ) < (twoE G S : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT
  have F1 : ∀ v ∈ S, 1 + gP f ((WS G S v).card : ℝ) ((twoE G (WS G S v) : ℝ) / 2)
      ≤ (alphaIn G S : ℝ) := by
    intro v hv
    have h1 := ih (WS G S v) (WS_ssubset G hv)
    have h2 : 1 + alphaIn G (WS G S v) ≤ alphaIn G S := greedy_step G hv
    have h2' : (1 : ℝ) + (alphaIn G (WS G S v) : ℝ) ≤ (alphaIn G S : ℝ) := by
      exact_mod_cast h2
    linarith
  have F2 : (S.card : ℝ)
        + (∑ v ∈ S, gP f ((WS G S v).card : ℝ) ((twoE G (WS G S v) : ℝ) / 2))
      ≤ (S.card : ℝ) * (alphaIn G S : ℝ) := by
    have h := Finset.sum_le_sum F1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at h
    simpa using h
  have hXpos : 0 < ∑ v ∈ S, ((WS G S v).card : ℝ) := by
    have h1 : ((WS G S v₀).card : ℝ) ≤ ∑ v ∈ S, ((WS G S v).card : ℝ) :=
      Finset.single_le_sum (f := fun v => ((WS G S v).card : ℝ))
        (fun v _ => Nat.cast_nonneg _) hv₀
    have h2 : 0 < ((WS G S v₀).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 hne₀
    linarith
  have hY : ∑ v ∈ S, ((twoE G (WS G S v) : ℝ) / 2)
      = ((S.card : ℝ) * (twoE G S : ℝ)
          - 2 * ∑ u ∈ S, ((nbIn G S u : ℝ)) ^ 2) / 2 := by
    rw [← Finset.sum_div, sum_twoE_WS G hG S]
  have hY0 : 0 ≤ ∑ v ∈ S, ((twoE G (WS G S v) : ℝ) / 2) :=
    Finset.sum_nonneg (fun v _ => by positivity)
  have hzero : ∀ v ∈ S, ((WS G S v).card : ℝ) = 0 →
      (twoE G (WS G S v) : ℝ) / 2 = 0 := by
    intro v _ h
    have h' : (WS G S v).card = 0 := by exact_mod_cast h
    rw [Finset.card_eq_zero.1 h']
    simp [twoE]
  have hJ : gP f ((∑ v ∈ S, ((WS G S v).card : ℝ)) / S.card)
                 ((∑ v ∈ S, ((twoE G (WS G S v) : ℝ) / 2)) / S.card)
      ≤ (∑ v ∈ S, gP f ((WS G S v).card : ℝ) ((twoE G (WS G S v) : ℝ) / 2))
          / S.card :=
    perspective_jensen_avg S (fun v => ((WS G S v).card : ℝ))
      (fun v => (twoE G (WS G S v) : ℝ) / 2) hf.conv hne
      (fun v _ => Nat.cast_nonneg _) (fun v _ => by positivity) hzero
  exact assemble_real hf hn hTpos (sum_card_WS_real G S) hXpos hY hY0
    (cs_degrees G S) hJ F2

theorem shearer_card_le {f : ℝ → ℝ} (hf : ShearerLike f) (h0 : f 0 ≤ 1)
    (hG : G.CliqueFree 3) (S : Finset V) {m : ℕ} (hm : alphaIn G S ≤ m) :
    (S.card : ℝ) * f m ≤ m := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have hmain := shearer_main G hf h0 hG S
  have hTm : twoE G S ≤ S.card * m := by
    calc twoE G S = ∑ v ∈ S, nbIn G S v := rfl
      _ ≤ ∑ v ∈ S, m :=
          Finset.sum_le_sum (fun v _ => (nbIn_le_alphaIn G hG S v).trans hm)
      _ = S.card * m := by simp
  have hT : (twoE G S : ℝ) / S.card ≤ m := by
    rw [div_le_iff₀ hn]
    have h' : (twoE G S : ℝ) ≤ (S.card : ℝ) * m := by exact_mod_cast hTm
    linarith [mul_comm (S.card : ℝ) (m : ℝ)]
  have hfm : f m ≤ f ((twoE G S : ℝ) / S.card) :=
    hf.anti (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (Nat.cast_nonneg m)) hT
  have hL : gP f S.card ((twoE G S : ℝ) / 2) = S.card * f ((twoE G S : ℝ) / S.card) := by
    simp only [gP, hn.ne', ↓reduceIte]
    have e : 2 * ((twoE G S : ℝ) / 2) / S.card = (twoE G S : ℝ) / S.card := by ring
    rw [e]
  calc (S.card : ℝ) * f m
      ≤ S.card * f ((twoE G S : ℝ) / S.card) := mul_le_mul_of_nonneg_left hfm hn.le
    _ = gP f S.card ((twoE G S : ℝ) / 2) := hL.symm
    _ ≤ alphaIn G S := hmain
    _ ≤ m := by exact_mod_cast hm

theorem shearer_card_le_ext (hG : G.CliqueFree 3) (S : Finset V) {m : ℕ}
    (hm : alphaIn G S ≤ m) : (S.card : ℝ) * shearerFExt m ≤ m :=
  shearer_card_le G shearerFExt_is_ShearerLike shearerFExt_zero.le hG S hm

theorem shearer_explicit_bound (hG : G.CliqueFree 3) (S : Finset V) {m : ℕ}
    (hm3 : 3 ≤ m) (hlog : 1 < Real.log m) (hm : alphaIn G S ≤ m) :
    (S.card : ℝ) ≤ (m : ℝ) ^ 2 / (Real.log m - 1) := by
  have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hm_pos : (0 : ℝ) < m := by linarith
  have hlog_pos : 0 < Real.log m - 1 := sub_pos.mpr hlog
  have h0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have h1 : (m : ℝ) ≠ 1 := ne_of_gt hm_gt1
  have heq : shearerFExt m = shearerF m := shearerFExt_eq_shearerF h0 h1
  have hlow : (Real.log m - 1) / m ≤ shearerFExt m := by
    rw [heq]; exact shearerF_ge_log_sub_one_div hm_gt1
  have hmain := shearer_card_le_ext G hG S hm
  have hmul : (S.card : ℝ) * ((Real.log m - 1) / m) ≤ m :=
    (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg _)).trans hmain
  rw [le_div_iff₀ hlog_pos]
  have hmul' : (S.card : ℝ) * (Real.log m - 1) ≤ (m : ℝ) * m := by
    rw [← div_le_iff₀ hm_pos]
    linarith [show (S.card : ℝ) * (Real.log m - 1) / m =
      (S.card : ℝ) * ((Real.log m - 1) / m) by ring]
  nlinarith [sq (m : ℝ)]

end GraphAssembly
end Erdos165

#print axioms Erdos165.shearer_main
#print axioms Erdos165.shearer_card_le_ext
#print axioms Erdos165.shearer_explicit_bound
