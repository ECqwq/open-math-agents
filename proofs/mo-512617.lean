import OMAStatements.S_mo_512617
import Mathlib

/-!
# A uniform lower bound for adjacent disjoint random subset sums

Credit: @ECqwq. This proves the merged MathOverflow 512617 target with
c = 1/192. For a disjoint pair use the small-ball probability of two iid
sums. For a third set, bound two independent signed uniform densities
and integrate over a triangle. The balanced sample second moment pays
for the possible overlaps. The final counting argument also covers ties.
The reduction and the original argument were shared in PR #177107 and
in project note #919861.
-/

section
open MeasureTheory Set

namespace SubsetSmallBall

private lemma integral_parabolic_window (m L : ℝ) (hL : 0 < L) :
    (∫ x, (Ioc (m-L) (m+L)).indicator (fun y : ℝ => (1-((y-m)/L)^2)^2) x) =
      16*L/15 := by
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have ht := intervalIntegral.integral_comp_sub_right
    (a := m-L) (b := m+L) (f := fun y : ℝ => (1-(y/L)^2)^2) m
  rw [ht, show m-L-m = -L by ring, show m+L-m = L by ring]
  have he (x : ℝ) : (1-(x/L)^2)^2 = 1 - (2/L^2)*x^2 + (1/L^4)*x^4 := by ring
  simp only [he]
  have h1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume (-L) L := continuous_const.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => (2/L^2)*x^2) volume (-L) L :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h4 : IntervalIntegrable (fun x : ℝ => (1/L^4)*x^4) volume (-L) L :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add (h1.sub h2) h4, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- A quadratic test function bounds the squared density in terms of its mass and
second moment about any center. No monotonicity or symmetry is required. -/
theorem quadratic_density_bound (f : ℝ → ℝ) (m L a : ℝ) (hL : 0 < L) (ha : 0 ≤ a)
    (hf : Integrable f) (hpos : ∀ᵐ x ∂volume, 0 ≤ f x)
    (hvar : Integrable (fun x => (x-m)^2*f x)) (henergy : Integrable (fun x => (f x)^2)) :
    2*a*((∫ x, f x) - (1/L^2)*(∫ x, (x-m)^2*f x)) - a^2*(16*L/15) ≤
      ∫ x, (f x)^2 := by
  let s := Ioc (m-L) (m+L)
  let q := fun x : ℝ => 1-((x-m)/L)^2
  let g := s.indicator (fun y => (q y)^2)
  have hg : Integrable g := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact Continuous.integrableOn_Ioc (by dsimp [q]; fun_prop)
  have hint : Integrable (fun x => 2*a*(f x-(1/L^2)*((x-m)^2*f x))) :=
    (hf.sub (hvar.const_mul (1/L^2))).const_mul (2*a)
  have hpoint : ∀ᵐ x ∂volume,
      2*a*(f x-(1/L^2)*((x-m)^2*f x)) - a^2*g x ≤ f x ^2 := by
    filter_upwards [hpos] with x hfx
    have hid : f x-(1/L^2)*((x-m)^2*f x) = f x * q x := by dsimp [q]; ring
    rw [hid]
    by_cases hs : x ∈ s
    · have hgx : g x = (q x)^2 := indicator_of_mem hs _
      rw [hgx]
      nlinarith [sq_nonneg (f x-a*q x)]
    · have hgx : g x = 0 := indicator_of_notMem hs _
      have hq : q x ≤ 0 := by
        have hh : x ≤ m-L ∨ m+L < x := by
          by_contra! neg
          exact hs ⟨neg.1, neg.2⟩
        rcases hh with hx | hx
        · have hxl : (x-m)/L ≤ -1 := (div_le_iff₀ hL).mpr (by linarith)
          dsimp [q]
          nlinarith [sq_nonneg ((x-m)/L+1)]
        · have hxr : 1 ≤ (x-m)/L := (le_div_iff₀ hL).mpr (by linarith)
          dsimp [q]
          nlinarith [sq_nonneg ((x-m)/L-1)]
      have hneg : 2*a*(f x*q x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (by positivity) (mul_nonpos_of_nonneg_of_nonpos hfx hq)
      rw [hgx, mul_zero, sub_zero]
      exact hneg.trans (sq_nonneg _)
  have hm := integral_mono_ae (hint.sub (hg.const_mul (a^2))) henergy hpoint
  change (∫ x, 2*a*(f x-(1/L^2)*((x-m)^2*f x)) - a^2*g x) ≤ _ at hm
  rw [integral_sub hint (hg.const_mul _), integral_const_mul, integral_const_mul,
      integral_sub hf (hvar.const_mul _), integral_const_mul] at hm
  have hval : (∫ x, g x) = 16*L/15 := integral_parabolic_window m L hL
  simpa only [hval] using hm

/-- With variance at most s²/10, the bound suffices for the subset-sum window. -/
theorem density_energy_lower (f : ℝ → ℝ) (m s : ℝ) (hs : 0 < s)
    (hf : Integrable f) (hpos : ∀ᵐ x ∂volume, 0 ≤ f x)
    (hvar : Integrable (fun x => (x-m)^2*f x)) (henergy : Integrable (fun x => (f x)^2))
    (hmass : (∫ x, f x) = 1) (hbound : (∫ x, (x-m)^2*f x) ≤ s^2/10) :
    5/(6*s) ≤ ∫ x, (f x)^2 := by
  have h := quadratic_density_bound f m (2*s/3) (1/s) (by positivity) (by positivity)
    hf hpos hvar henergy
  rw [hmass] at h
  apply le_trans _ h
  calc
    5/(6*s) ≤ 2*(1/s)*(1-(1/(2*s/3)^2)*(s^2/10)) - (1/s)^2*(16*(2*s/3)/15) := by
      field_simp
      nlinarith
    _ ≤ _ := by
      apply sub_le_sub_right
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sub_le_sub_left
      exact mul_le_mul_of_nonneg_left hbound (by positivity)

end SubsetSmallBall
end

section
open MeasureTheory Set Function

namespace SubsetSmallBall

/-- The indicator of the width-h window about a center y. -/
noncomputable def box (h y x : ℝ) : ℝ :=
  if y-h/2 < x ∧ x ≤ y+h/2 then 1 else 0

private lemma box_indicator (h y : ℝ) :
    box h y = (Ioc (y-h/2) (y+h/2)).indicator (fun _ : ℝ => (1:ℝ)) := by
  ext x
  by_cases hx : x ∈ Ioc (y-h/2) (y+h/2)
  · rw [indicator_of_mem hx]
    exact if_pos hx
  · rw [indicator_of_notMem hx]
    exact if_neg hx

private lemma box_meas {α : Type*} [MeasurableSpace α] (h : ℝ) {Y X : α → ℝ}
    (hy : Measurable Y) (hx : Measurable X) : Measurable (fun z => box h (Y z) (X z)) := by
  unfold box
  exact Measurable.ite ((measurableSet_lt (hy.sub measurable_const) hx).inter
    (measurableSet_le hx (hy.add measurable_const))) measurable_const measurable_const

private lemma box_nonneg (h y x : ℝ) : 0 ≤ box h y x := by
  unfold box; split <;> norm_num

private lemma box_le_one (h y x : ℝ) : box h y x ≤ 1 := by
  unfold box; split <;> norm_num

private lemma box_set_mul (h y : ℝ) (v : ℝ → ℝ) :
    (fun x => v x * box h y x) = (Ioc (y-h/2) (y+h/2)).indicator v := by
  ext x
  by_cases hx : x ∈ Ioc (y-h/2) (y+h/2)
  · simp only [box_indicator, indicator_of_mem hx, mul_one]
  · simp only [box_indicator, indicator_of_notMem hx, mul_zero]

private lemma box_integrable (h y : ℝ) : Integrable (box h y) := by
  rw [box_indicator, integrable_indicator_iff measurableSet_Ioc]
  exact continuous_const.integrableOn_Ioc

private lemma box_integral (h y : ℝ) (hh : 0 < h) : ∫ x, box h y x = h := by
  rw [box_indicator, integral_indicator measurableSet_Ioc, setIntegral_const,
    Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
  ring

private lemma box_second_integral (h y m : ℝ) (hh : 0 < h) :
    ∫ x, (x-m)^2*box h y x = h*((y-m)^2 + h^2/12) := by
  rw [box_set_mul, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  have ht := intervalIntegral.integral_comp_sub_right (a := y-h/2) (b := y+h/2)
    (f := fun t : ℝ => t^2) m
  rw [ht, integral_pow]
  ring

private lemma nonneg_prod_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α × ℝ → ℝ} (hg : Measurable g) (hn : ∀ z, 0 ≤ g z)
    (hinner : ∀ y, Integrable (fun x => g (y,x)))
    (houter : Integrable (fun y => ∫ x, g (y,x)) μ) : Integrable g (μ.prod volume) := by
  apply (integrable_prod_iff hg.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ hinner, ?_⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _)] using houter

/-- Convolution with the uniform law on the centered interval of length h. -/
noncomputable def smooth (μ : Measure ℝ) (h x : ℝ) : ℝ := (∫ y, box h y x ∂μ) / h

private lemma box_prod (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) (hh : 0 < h) :
    Integrable (fun p : ℝ × ℝ => box h p.1 p.2) (μ.prod volume) := by
  refine nonneg_prod_integrable (box_meas h measurable_fst measurable_snd)
    (fun p => box_nonneg _ _ _) (box_integrable h) ?_
  simp only [box_integral h _ hh]
  exact integrable_const _

lemma smooth_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) (hh : 0 < h) :
    Integrable (smooth μ h) := (box_prod μ h hh).integral_prod_right.div_const h

lemma smooth_nonneg (μ : Measure ℝ) (h : ℝ) (hh : 0 < h) (x : ℝ) : 0 ≤ smooth μ h x :=
  div_nonneg (integral_nonneg fun y => box_nonneg h y x) hh.le

lemma smooth_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) (hh : 0 < h) :
    ∫ x, smooth μ h x = 1 := by
  simp only [smooth, integral_div]
  rw [← integral_integral_swap (f := fun y x => box h y x) (box_prod μ h hh)]
  simp [box_integral h _ hh, hh.ne']

private lemma weighted_prod (μ : Measure ℝ) [IsProbabilityMeasure μ] (h m : ℝ) (hh : 0 < h)
    (hvar : Integrable (fun y : ℝ => (y-m)^2) μ) :
    Integrable (fun p : ℝ × ℝ => (p.2-m)^2*box h p.1 p.2) (μ.prod volume) := by
  refine nonneg_prod_integrable ((measurable_snd.sub measurable_const).pow_const 2 |>.mul
    (box_meas h measurable_fst measurable_snd)) (fun p => mul_nonneg (sq_nonneg _) (box_nonneg _ _ _)) ?_ ?_
  · intro y
    rw [box_set_mul, integrable_indicator_iff measurableSet_Ioc]
    exact Continuous.integrableOn_Ioc (by fun_prop)
  · simp only [box_second_integral h _ m hh]
    exact (hvar.add (integrable_const _)).const_mul _

lemma smooth_second_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (h m : ℝ) (hh : 0 < h)
    (hvar : Integrable (fun y : ℝ => (y-m)^2) μ) :
    Integrable (fun x => (x-m)^2*smooth μ h x) := by
  have hi := (weighted_prod μ h m hh hvar).integral_prod_right.div_const h
  convert hi using 1
  ext x
  simp [smooth, integral_const_mul, mul_div_assoc]

lemma smooth_second (μ : Measure ℝ) [IsProbabilityMeasure μ] (h m : ℝ) (hh : 0 < h)
    (hvar : Integrable (fun y : ℝ => (y-m)^2) μ) :
    ∫ x, (x-m)^2 * smooth μ h x = (∫ y, (y-m)^2 ∂μ) + h^2/12 := by
  simp only [smooth, ← mul_div_assoc, ← integral_const_mul, integral_div]
  rw [← integral_integral_swap (f := fun y x => (x-m)^2*box h y x) (weighted_prod μ h m hh hvar)]
  simp only [box_second_integral h _ m hh, integral_const_mul,
    integral_add hvar (integrable_const (h^2/12)), integral_const, probReal_univ, one_smul]
  field_simp

private lemma overlap_prod (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) (hh : 0 < h) :
    Integrable (fun z : (ℝ × ℝ) × ℝ => box h z.1.1 z.2 * box h z.1.2 z.2)
      ((μ.prod μ).prod volume) := by
  let K := fun z : (ℝ × ℝ) × ℝ => box h z.1.1 z.2 * box h z.1.2 z.2
  have hm : Measurable K :=
    (box_meas h (measurable_fst.comp measurable_fst) measurable_snd).mul
    (box_meas h (measurable_snd.comp measurable_fst) measurable_snd)
  have hn (z) : 0 ≤ K z := mul_nonneg (box_nonneg _ _ _) (box_nonneg _ _ _)
  have hi (p : ℝ × ℝ) : Integrable (fun x => K (p,x)) := by
    dsimp only [K]
    rw [box_set_mul]
    exact (box_integrable h p.1).indicator measurableSet_Ioc
  refine nonneg_prod_integrable hm hn hi ?_
  apply (integrable_const h).mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun x => hn (p,x)))]
  calc
    _ ≤ ∫ x, box h p.1 x := integral_mono (hi p) (box_integrable _ _) (fun x =>
      mul_le_of_le_one_right (box_nonneg _ _ _) (box_le_one _ _ _))
    _ = h := box_integral h p.1 hh

private lemma overlap_at (h : ℝ) (hh : 0 < h) (p : ℝ × ℝ) :
    (∫ x, box h p.1 x * box h p.2 x) ≤ h * (if |p.1-p.2| ≤ h then (1:ℝ) else 0) := by
  by_cases hp : |p.1-p.2| ≤ h
  · simp only [hp, ↓reduceIte, mul_one]
    have hi : Integrable (fun x => box h p.1 x * box h p.2 x) := by
      rw [box_set_mul]
      exact (box_integrable h p.1).indicator measurableSet_Ioc
    calc
      _ ≤ ∫ x, box h p.1 x := integral_mono hi (box_integrable _ _) (fun x =>
        mul_le_of_le_one_right (box_nonneg _ _ _) (box_le_one _ _ _))
      _ = h := box_integral h p.1 hh
  · have hz (x : ℝ) : box h p.1 x * box h p.2 x = 0 := by
      by_cases h₁ : p.1-h/2<x ∧ x≤p.1+h/2
      · have h₂ : ¬(p.2-h/2<x ∧ x≤p.2+h/2) := by
          intro h₂
          exact hp (abs_le.mpr ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩)
        simp [box, h₁, h₂]
      · simp [box, h₁]
    simp [hp, hz]

private lemma smooth_sq_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (h x : ℝ) :
    (smooth μ h x)^2 =
      (∫ p : ℝ × ℝ, box h p.1 x * box h p.2 x ∂μ.prod μ) / h^2 := by
  rw [integral_prod_mul (fun y => box h y x) (fun y => box h y x)]
  rw [smooth, div_pow, sq]

lemma smooth_sq_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) (hh : 0 < h) :
    Integrable (fun x => (smooth μ h x)^2) := by
  simp only [smooth_sq_eq]
  exact (overlap_prod μ h hh).integral_prod_right.div_const (h^2)

lemma smooth_overlap_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) (hh : 0 < h) :
    h*(∫ x, (smooth μ h x)^2) ≤ (μ.prod μ).real {p : ℝ × ℝ | |p.1-p.2| ≤ h} := by
  let A := {p : ℝ × ℝ | |p.1-p.2| ≤ h}
  have hm : MeasurableSet A := measurableSet_le (measurable_fst.sub measurable_snd).abs measurable_const
  have he (p : ℝ × ℝ) : (if |p.1-p.2| ≤ h then (1:ℝ) else 0) =
      A.indicator (fun _ : ℝ × ℝ => (1:ℝ)) p := by
    by_cases hp : p ∈ A
    · rw [indicator_of_mem hp]
      exact if_pos hp
    · rw [indicator_of_notMem hp]
      exact if_neg hp
  have hr : Integrable (fun p => h * A.indicator (fun _ : ℝ × ℝ => (1:ℝ)) p) (μ.prod μ) :=
    ((integrable_const (1:ℝ)).indicator hm).const_mul h
  have hbound := integral_mono (overlap_prod μ h hh).integral_prod_left hr
    (fun p => (overlap_at h hh p).trans_eq (congrArg (h * ·) (he p)))
  change (∫ p : ℝ × ℝ, ∫ x, box h p.1 x * box h p.2 x ∂volume ∂μ.prod μ) ≤ _ at hbound
  rw [integral_const_mul, integral_indicator_const _ hm, smul_eq_mul, mul_one] at hbound
  simp only [smooth_sq_eq, integral_div]
  rw [← integral_integral_swap (f := fun (p : ℝ × ℝ) x => box h p.1 x * box h p.2 x)
     (overlap_prod μ h hh)]
  calc
    _ = (∫ p : ℝ × ℝ, ∫ x, box h p.1 x * box h p.2 x ∂volume ∂μ.prod μ) / h := by field_simp
    _ ≤ _ := (div_le_iff₀ hh).mpr (by simpa only [mul_comm h] using hbound)

/-- A distribution-free small-ball inequality. The variables are two independent
samples of the same law. The bound uses only a centered second moment of one sample. -/
theorem iid_close (μ : Measure ℝ) [IsProbabilityMeasure μ] (m s h : ℝ) (hs : 0 < s)
    (hh : 0 < h) (hsize : h ≤ s/32) (hvar : Integrable (fun y : ℝ => (y-m)^2) μ)
    (hbound : (∫ y, (y-m)^2 ∂μ) ≤ s^2/12) :
    5*h/(6*s) ≤ (μ.prod μ).real {p : ℝ × ℝ | |p.1-p.2| ≤ h} := by
  have hsec : (∫ x, (x-m)^2*smooth μ h x) ≤ s^2/10 := by
    rw [smooth_second μ h m hh hvar]
    have hsq := mul_self_le_mul_self hh.le hsize
    nlinarith [sq_nonneg s]
  have hen := density_energy_lower (smooth μ h) m s hs (smooth_integrable μ h hh)
    (ae_of_all _ (smooth_nonneg μ h hh)) (smooth_second_integrable μ h m hh hvar)
    (smooth_sq_integrable μ h hh) (smooth_mass μ h hh) hsec
  calc
    5*h/(6*s) = h*(5/(6*s)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hen hh.le).trans (smooth_overlap_bound μ h hh)

/-- Swapping the samples exchanges the two orientations of the close-pair event. -/
theorem oriented_close_eq_half_of_ae_ne (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ)
    (hne : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.1 ≠ p.2) :
    (μ.prod μ).real {p : ℝ × ℝ | p.1 < p.2 ∧ p.2-p.1 ≤ h} =
      (μ.prod μ).real {p : ℝ × ℝ | |p.1-p.2| ≤ h} / 2 := by
  let A := {p : ℝ × ℝ | p.1 < p.2 ∧ p.2-p.1 ≤ h}
  let B := Prod.swap ⁻¹' A
  have hA : MeasurableSet A := (measurableSet_lt measurable_fst measurable_snd).inter
    (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const)
  have hB : MeasurableSet B := measurable_swap hA
  have hd : Disjoint A B := Set.disjoint_left.mpr (fun _ ha hb => (lt_asymm ha.1 hb.1))
  have hsw : (μ.prod μ).real B = (μ.prod μ).real A :=
    Measure.measurePreserving_swap.measureReal_preimage hA.nullMeasurableSet
  have he : (μ.prod μ).real (A ∪ B) = (μ.prod μ).real {p : ℝ × ℝ | |p.1-p.2| ≤ h} := by
    apply measureReal_congr
    filter_upwards [hne] with p hp
    apply propext
    change (p.1 < p.2 ∧ p.2-p.1 ≤ h ∨ p.2 < p.1 ∧ p.1-p.2 ≤ h) ↔ |p.1-p.2| ≤ h
    rcases lt_or_gt_of_ne hp with hl | hl
    · simp only [hl, not_lt_of_ge hl.le, true_and, false_and, or_false,
        abs_of_nonpos (sub_nonpos.mpr hl.le), neg_sub]
    · simp only [hl, not_lt_of_ge hl.le, true_and, false_and, false_or,
        abs_of_nonneg (sub_nonneg.mpr hl.le)]
  change (μ.prod μ).real A = _
  rw [← he, measureReal_union hd hB, hsw]
  ring

theorem oriented_close_eq_half (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h : ℝ) :
    (μ.prod μ).real {p : ℝ × ℝ | p.1 < p.2 ∧ p.2-p.1 ≤ h} =
      (μ.prod μ).real {p : ℝ × ℝ | |p.1-p.2| ≤ h} / 2 := by
  apply oriented_close_eq_half_of_ae_ne
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
  filter_upwards with y
  filter_upwards [μ.ae_ne y] with z hz
  exact hz.symm

/-- A lower bound for a positive gap of at most h between two atomless iid samples. -/
theorem iid_oriented_close (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (m s h : ℝ) (hs : 0 < s) (hh : 0 < h) (hsize : h ≤ s/32)
    (hvar : Integrable (fun y : ℝ => (y-m)^2) μ) (hbound : (∫ y, (y-m)^2 ∂μ) ≤ s^2/12) :
    5*h/(12*s) ≤ (μ.prod μ).real {p : ℝ × ℝ | p.1 < p.2 ∧ p.2-p.1 ≤ h} := by
  rw [oriented_close_eq_half]
  calc
    5*h/(12*s) = (5*h/(6*s))/2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (iid_close μ m s h hs hh hsize hvar hbound) (by norm_num)

end SubsetSmallBall
end

section
/-!
Second moment of a uniformly sampled fixed-size subset against a balanced
signed population. The off-diagonal correction is the number of samples
containing one prescribed point and avoiding a second.
-/

namespace SubsetProfile

open Finset

abbrev samples (k j : ℕ) := (univ : Finset (Fin k)).powersetCard j

def imbalance {k : ℕ} (s t u : Finset (Fin k)) : ℝ :=
  ((s ∩ u).card : ℝ) - (t ∩ u).card

private def mark {k : ℕ} (s : Finset (Fin k)) (a : Fin k) : ℝ :=
  if a ∈ s then 1 else 0

private lemma sum_mark {k : ℕ} (s : Finset (Fin k)) : ∑ a, mark s a = (s.card:ℝ) := by
  simp [mark]

private lemma inter_mark {k : ℕ} (s u : Finset (Fin k)) :
    ∑ a, mark s a * mark u a = ((s ∩ u).card:ℝ) := by
  rw [← sum_mark]
  apply sum_congr rfl
  intro a _
  by_cases hs : a ∈ s <;> by_cases hu : a ∈ u <;> simp [mark, hs, hu]

private lemma first_inclusion {k j : ℕ} (hj : 1 ≤ j) (a : Fin k) :
    ∑ u ∈ samples k j, mark u a = ((k-1).choose (j-1):ℝ) := by
  have h := card_filter_powersetCard_subset {a} (univ : Finset (Fin k)) j
    (subset_univ _) (by simpa)
  simpa [mark, samples] using congrArg (fun x : ℕ => (x:ℝ)) h

private lemma separation_count {k j : ℕ} (hj : 1 ≤ j) (a b : Fin k) (hab : a ≠ b) :
    ∑ u ∈ samples k j, (if a ∈ u ∧ b ∉ u then (1:ℝ) else 0) =
      ((k-2).choose (j-1):ℝ) := by
  classical
  have hs : ({a} : Finset (Fin k)) ⊆ univ.erase b := by simpa using hab
  have he : (samples k j).filter (fun u => a ∈ u ∧ b ∉ u) =
      ((univ.erase b).powersetCard j).filter (fun u => {a} ⊆ u) := by
    ext u
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, singleton_subset_iff]
    constructor
    · rintro ⟨hc, ha, hb⟩
      exact ⟨⟨fun x hx => mem_erase.mpr ⟨fun eq => hb (eq ▸ hx), mem_univ _⟩, hc⟩, ha⟩
    · rintro ⟨⟨hsub, hc⟩, ha⟩
      exact ⟨hc, ha, fun hh => notMem_erase _ _ (hsub hh)⟩
  rw [sum_boole, he, card_filter_powersetCard_subset _ _ _ hs (by simpa)]
  simp [card_erase_of_mem, Nat.sub_sub]

private lemma inclusion_kernel {k j : ℕ} (hj : 1≤j) (a b : Fin k) :
    ∑ u ∈ samples k j, mark u a * mark u b =
      (((k-1).choose (j-1):ℝ) - (k-2).choose (j-1)) +
        (if a=b then ((k-2).choose (j-1):ℝ) else 0) := by
  by_cases hab : a=b
  · subst b
    simp only [if_true, sub_add_cancel]
    rw [← first_inclusion hj a]
    apply sum_congr rfl
    intro u _
    by_cases h : a ∈ u <;> simp [mark, h]
  · rw [if_neg hab, add_zero, ← first_inclusion hj a, ← separation_count hj a b hab,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    by_cases ha : a ∈ u <;> by_cases hb : b ∈ u <;> simp [mark, ha, hb]

private lemma expand_balanced {k j : ℕ} (hj : 1 ≤ j) (z : Fin k → ℝ)
    (hz : ∑ a, z a = 0) :
    ∑ u ∈ samples k j, (∑ a, z a * mark u a)^2 =
      ((k-2).choose (j-1):ℝ) * ∑ a, z a ^ 2 := by
  classical
  let d : ℝ := (k-2).choose (j-1)
  let c : ℝ := ((k-1).choose (j-1):ℝ) - d
  have hswap :
      ∑ u ∈ samples k j, (∑ a, z a * mark u a)^2 =
      ∑ a, ∑ b, (z a * z b) * (∑ u ∈ samples k j, mark u a * mark u b) := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro u _
    ring
  rw [hswap]
  have hone (a : Fin k) :
      ∑ b, (z a * z b) * (∑ u ∈ samples k j, mark u a * mark u b) = d * z a ^ 2 := by
    simp_rw [inclusion_kernel hj]
    change (∑ b, z a * z b * (c + if a=b then d else 0)) = _
    simp only [mul_add, sum_add_distrib]
    have hzero : ∑ b, z a * z b * c = 0 := by
      simp only [← sum_mul, ← mul_sum, hz, mul_zero, zero_mul]
    rw [hzero, zero_add]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq]
    simp [sq, mul_comm]
  rw [sum_congr rfl (fun a _ => hone a), ← mul_sum]

theorem imbalance_sum_sq {k j : ℕ} (hj : 1 ≤ j) (s t : Finset (Fin k))
    (hs : s.card = j) (ht : t.card = j) (hd : Disjoint s t) :
    ∑ u ∈ samples k j, imbalance s t u ^ 2 = 2*(j:ℝ)*(k-2).choose (j-1) := by
  let z := fun a => mark s a - mark t a
  have hbal : ∑ a, z a = 0 := by simp [z, sum_sub_distrib, sum_mark, hs, ht]
  have henergy : ∑ a, z a ^ 2 = 2*(j:ℝ) := by
    have hz (a : Fin k) : z a ^ 2 = mark s a + mark t a := by
      by_cases ha : a ∈ s
      · have hb := disjoint_left.mp hd ha
        simp [z, mark, ha, hb]
      · by_cases hb : a ∈ t <;> simp [z, mark, ha, hb]
    simp only [hz, sum_add_distrib, sum_mark, hs, ht, two_mul]
  have hvalue (u) : imbalance s t u = ∑ a, z a * mark u a := by
    simp [imbalance, z, sub_mul, sum_sub_distrib, inter_mark]
  rw [sum_congr rfl (fun u _ => congrArg (·^2) (hvalue u)), expand_balanced hj z hbal,
    henergy, mul_comm]

private lemma separation_choose {k j : ℕ} (hj : 1≤j) (hk : 2*j≤k) :
    k*(k-1)*((k-2).choose (j-1)) = k.choose j * j * (k-j) := by
  have h1 := Nat.add_one_mul_choose_eq (k-1) (j-1)
  have h2 := Nat.choose_mul_succ_eq (k-2) (j-1)
  rw [show k-1+1=k by omega, show j-1+1=j by omega] at h1
  rw [show k-2+1=k-1 by omega, show k-1-(j-1)=k-j by omega] at h2
  calc
    _ = k * (((k-2).choose (j-1)) * (k-1)) := by ring
    _ = _ := by rw [h2, ← Nat.mul_assoc, h1]

theorem imbalance_mean_sq {k j : ℕ} (hj : 1≤j) (hk : 2*j≤k) (s t : Finset (Fin k))
    (hs : s.card = j) (ht : t.card = j) (hd : Disjoint s t) :
    (∑ u ∈ samples k j, imbalance s t u ^ 2) / (k.choose j : ℝ) =
      2*(j:ℝ)^2*((k:ℝ)-j)/((k:ℝ)*(k-1)) := by
  rw [imbalance_sum_sq hj s t hs ht hd]
  have hm : 0 < k.choose j := Nat.choose_pos (by omega)
  have hcast : (k:ℝ)*(k-1)*((k-2).choose (j-1):ℝ) = (k.choose j:ℝ)*j*(k-j:ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sub (by omega : 1≤k),
      Nat.cast_sub (by omega : j≤k), Nat.cast_one] using
      congrArg (fun x : ℕ => (x:ℝ)) (separation_choose hj hk)
  have hkr : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hm' : (0:ℝ) < k.choose j := by exact_mod_cast hm
  apply (div_eq_div_iff hm'.ne' (mul_ne_zero (by linarith) (by linarith))).2
  linear_combination 2*(j:ℝ)*hcast

theorem imbalance_mean_sq_le {k j : ℕ} (hj : 1≤j) (hk : 2*j≤k) (s t : Finset (Fin k))
    (hs : s.card=j) (ht : t.card=j) (hd : Disjoint s t) :
    (∑ u ∈ samples k j, imbalance s t u ^ 2) / (k.choose j : ℝ) ≤ j := by
  rw [imbalance_mean_sq hj hk s t hs ht hd]
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h2 : 2*(j:ℝ) ≤ k := by exact_mod_cast hk
  have hprod : (2*(j:ℝ))*(k-j) ≤ (k:ℝ)*(k-1) := by gcongr; linarith
  apply (div_le_iff₀ (mul_pos (by linarith) (by linarith))).2
  nlinarith [mul_le_mul_of_nonneg_left hprod (show (0:ℝ)≤j by positivity)]

private lemma inter_card_lt {k j : ℕ} {s u : Finset (Fin k)} (hs : s.card=j)
    (hu : u.card=j) (hne : u≠s) : (s ∩ u).card < j := by
  by_contra! h
  have hsu : s ∩ u = s := eq_of_subset_of_card_le inter_subset_left (by omega)
  have hl : s ⊆ u := hsu ▸ (inter_subset_right : s ∩ u ⊆ u)
  exact hne (eq_of_subset_of_card_le hl (by omega)).symm

private lemma reciprocal_bound {a v : ℝ} (ha : 1 ≤ a) (hv₁ : -(a-1) ≤ v) (hv₂ : v ≤ a-1) :
    1/Real.sqrt (a^2-v^2) ≤ 1/a + v^2/a^2 := by
  have hsq := sq_le_sq' hv₁ hv₂
  have hrad : 1 ≤ a^2-v^2 := by nlinarith
  let h := Real.sqrt (a^2-v^2)
  have hh : 1 ≤ h := Real.one_le_sqrt.mpr hrad
  have hid : h^2 = a^2-v^2 := Real.sq_sqrt (by linarith)
  have hsmall : h ≤ a := by nlinarith [sq_nonneg v]
  have hdom : a ≤ h*(a+h) := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0≤a+h)]
  change 1/h ≤ 1/a + v^2/a^2
  have ah : 0 < a := by linarith
  have hp : 0 < h := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hdom (sub_nonneg.mpr hsmall),
    congrArg (fun x : ℝ => h*x) hid]

theorem sum_inverse_sqrt_le {k j : ℕ} (hj : 1≤j) (hk : 2*j≤k) (s t : Finset (Fin k))
    (hs : s.card=j) (ht : t.card=j) (hd : Disjoint s t) :
    (∑ u ∈ (samples k j).filter (fun u => u ≠ s ∧ u ≠ t),
      1 / Real.sqrt ((j:ℝ)^2 - imbalance s t u ^ 2)) ≤ 2*(k.choose j : ℝ)/j := by
  classical
  let A := samples k j
  let B := A.filter (fun u => u ≠ s ∧ u ≠ t)
  have hm : 0 < k.choose j := Nat.choose_pos (by omega)
  have hm' : (0:ℝ) < k.choose j := by exact_mod_cast hm
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjpos : (0:ℝ)<j := by linarith
  have sumsq : ∑ u ∈ A, imbalance s t u^2 ≤ (j:ℝ)*k.choose j :=
    (div_le_iff₀ hm').mp (imbalance_mean_sq_le hj hk s t hs ht hd)
  calc
    _ ≤ ∑ u ∈ B, (1/(j:ℝ) + imbalance s t u ^ 2 / (j:ℝ)^2) := by
      apply sum_le_sum
      intro u hu
      obtain ⟨hU, hne_s, hne_t⟩ := mem_filter.mp hu
      have hsize := (mem_powersetCard.mp hU).2
      have h1 := inter_card_lt hs hsize hne_s
      have h2 := inter_card_lt ht hsize hne_t
      have h1' : ((s∩u).card:ℝ)+1 ≤ j := by exact_mod_cast h1
      have h2' : ((t∩u).card:ℝ)+1 ≤ j := by exact_mod_cast h2
      have hn1 : (0:ℝ) ≤ (s∩u).card := by positivity
      have hn2 : (0:ℝ) ≤ (t∩u).card := by positivity
      apply reciprocal_bound hj' <;> unfold imbalance <;> linarith
    _ ≤ ∑ u ∈ A, (1/(j:ℝ) + imbalance s t u ^ 2 / (j:ℝ)^2) := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (k.choose j:ℝ)/j + (∑ u ∈ A, imbalance s t u^2)/(j:ℝ)^2 := by
      simp [sum_add_distrib, A, samples, card_powersetCard, div_eq_mul_inv,
        Finset.sum_mul]
    _ ≤ (k.choose j:ℝ)/j + ((j:ℝ)*k.choose j)/(j:ℝ)^2 := by gcongr
    _ = _ := by field_simp; ring

end SubsetProfile
end

section
/-!
For independent real variables A, B, C, control the small-gap event
0 < A+C, 0 < B-C, A+B ≤ h by the two density bounds and h²/2.
-/

namespace SubsetTriangle

open Set MeasureTheory
open scoped ENNReal

def slice (c h : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 + c ∧ 0 < p.2 - c ∧ p.1 + p.2 ≤ h}

def event (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.1 + p.1 ∧ 0 < p.2.2 - p.1 ∧ p.2.1 + p.2.2 ≤ h}

lemma slice_meas (c h : ℝ) : MeasurableSet (slice c h) :=
  (measurableSet_lt measurable_const (measurable_fst.add measurable_const)).inter
    ((measurableSet_lt measurable_const (measurable_snd.sub measurable_const)).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

lemma event_meas (h : ℝ) : MeasurableSet (event h) :=
  (measurableSet_lt measurable_const (measurable_snd.fst.add measurable_fst)).inter
    ((measurableSet_lt measurable_const (measurable_snd.snd.sub measurable_fst)).inter
      (measurableSet_le (measurable_snd.fst.add measurable_snd.snd) measurable_const))

private lemma vertical_volume (c h x : ℝ) :
    volume (Prod.mk x ⁻¹' slice c h) =
      (Ioc (-c) (h-c)).indicator (fun y => ENNReal.ofReal (h-c-y)) x := by
  by_cases hx : x ∈ Ioc (-c) (h-c)
  · rw [indicator_of_mem hx]
    have hslice : Prod.mk x ⁻¹' slice c h = Ioc c (h-x) := by
      ext y
      change (0 < x+c ∧ 0 < y-c ∧ x+y ≤ h) ↔ c<y ∧ y≤h-x
      constructor
      · rintro ⟨_, hB, hs⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hB, hs⟩
        exact ⟨by linarith [hx.1], by linarith, by linarith⟩
    rw [hslice, Real.volume_Ioc]
    congr 1
    ring
  · rw [indicator_of_notMem hx]
    have hempty : Prod.mk x ⁻¹' slice c h = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      change 0 < x+c ∧ 0 < y-c ∧ x+y ≤ h at hy
      apply hx
      exact ⟨by linarith [hy.1], by linarith [hy.2.1, hy.2.2]⟩
    simp [hempty]

theorem volume_slice (c h : ℝ) (hh : 0 ≤ h) :
    (volume.prod volume) (slice c h) = ENNReal.ofReal (h^2/2) := by
  have hab : -c ≤ h-c := by linarith
  have hcont : Continuous (fun x : ℝ => h-c-x) := continuous_const.sub continuous_id
  have hint : IntegrableOn (fun x : ℝ => h-c-x) (Ioc (-c) (h-c)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hcont.intervalIntegrable _ _)
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc (-c) (h-c))] (fun x : ℝ => h-c-x) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
    exact sub_nonneg.mpr hx.2
  rw [Measure.prod_apply (slice_meas c h)]
  simp_rw [vertical_volume]
  rw [lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint hpos,
    ← intervalIntegral.integral_of_le hab]
  congr 1
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => h-c) (g := fun x : ℝ => x)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
  simp [intervalIntegral.integral_const, integral_id]
  ring

theorem slice_bound (μA μB : Measure ℝ) {a b : ℝ≥0∞}
    (ha : μA ≤ a • volume) (hb : μB ≤ b • volume) (c h : ℝ) (hh : 0 ≤ h) :
    (μA.prod μB) (slice c h) ≤ a*b*ENNReal.ofReal (h^2/2) := by
  calc
    _ ≤ ((a • (volume : Measure ℝ)).prod (b • (volume : Measure ℝ))) (slice c h) :=
      Measure.prod_mono ha hb _
    _ = _ := by
      rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.smul_apply, Measure.smul_apply,
        volume_slice c h hh]
      simp [mul_assoc]

theorem product_bound (μA μB μC : Measure ℝ) [SFinite μA] [SFinite μB]
    [IsProbabilityMeasure μC] {a b : ℝ≥0∞} (ha : μA ≤ a • volume) (hb : μB ≤ b • volume)
    (h : ℝ) (hh : 0 ≤ h) :
    (μC.prod (μA.prod μB)) (event h) ≤ a*b*ENNReal.ofReal (h^2/2) := by
  rw [Measure.prod_apply (event_meas h)]
  calc
    _ ≤ ∫⁻ _ : ℝ, a*b*ENNReal.ofReal (h^2/2) ∂μC :=
      lintegral_mono (fun c => slice_bound μA μB ha hb c h hh)
    _ = _ := by simp

theorem pullback_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B C : Ω → ℝ) (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (μA μB μC : Measure ℝ) [SFinite μA] [SFinite μB] [IsProbabilityMeasure μC]
    (hlaw : Measure.map (fun x => (C x, A x, B x)) μ ≤ μC.prod (μA.prod μB))
    {a b : ℝ≥0∞} (ha : μA ≤ a • volume) (hb : μB ≤ b • volume) (h : ℝ) (hh : 0 ≤ h) :
    μ {x | 0 < A x + C x ∧ 0 < B x - C x ∧ A x + B x ≤ h} ≤
      a*b*ENNReal.ofReal (h^2/2) := by
  let f := fun x => (C x, A x, B x)
  have hf : Measurable f := hC.prodMk (hA.prodMk hB)
  change μ (f ⁻¹' event h) ≤ _
  rw [← Measure.map_apply hf (event_meas h)]
  exact (hlaw (event h)).trans (product_bound μA μB μC ha hb h hh)

end SubsetTriangle
end

section
open Finset Set MeasureTheory

namespace SubsetDensity

/-- Squared Wallis bound, in integers and before division by the fair-bit denominator. -/
theorem central_square_bound (j : ℕ) : (j+1)*j.centralBinom^2 ≤ 16^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hrec := Nat.succ_mul_centralBinom_succ j
    have fac : (j+2)*(2*(2*j+1))^2 ≤ 16*(j+1)^3 := by nlinarith
    have h :
        (j+1)^2 * ((j+2)*(j+1).centralBinom^2) ≤ (j+1)^2 * 16^(j+1) := calc
      _ = (j+2)*((j+1)*(j+1).centralBinom)^2 := by ring
      _ = (j+2)*(2*(2*j+1))^2*j.centralBinom^2 := by rw [hrec]; ring
      _ ≤ 16*(j+1)^3 * j.centralBinom^2 := Nat.mul_le_mul_right _ fac
      _ = ((j+1)^2*16)*((j+1)*j.centralBinom^2) := by ring
      _ ≤ ((j+1)^2*16)*16^j := Nat.mul_le_mul_left _ ih
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h (by positivity)

theorem binomial_square_bound (n k : ℕ) : (n+1)*(n.choose k)^2 ≤ 2*4^n := by
  obtain ⟨j, hj | hj⟩ : ∃ j : ℕ, n=2*j ∨ n=2*j+1 := ⟨n/2, by omega⟩
  · subst n
    calc
      (2*j+1)*((2*j).choose k)^2 ≤ (2*(j+1))*j.centralBinom^2 := by
        gcongr
        · omega
        · exact Nat.choose_le_centralBinom k j
      _ = 2*((j+1)*j.centralBinom^2) := by ring
      _ ≤ 2*16^j := Nat.mul_le_mul_left _ (central_square_bound j)
      _ = _ := by rw [pow_mul]; norm_num
  · subst n
    have hk : (2*j+1).choose k ≤ 2*j.centralBinom := by
      cases k with
      | zero => simp only [Nat.choose_zero_right]; have := Nat.centralBinom_pos j; omega
      | succ k =>
        rw [Nat.choose_succ_succ]
        change (2*j).choose k + (2*j).choose (k+1) ≤ 2*j.centralBinom
        have h₁ := Nat.choose_le_centralBinom k j
        have h₂ := Nat.choose_le_centralBinom (k+1) j
        omega
    calc
      (2*j+1+1)*((2*j+1).choose k)^2 ≤ (2*j+1+1)*(2*j.centralBinom)^2 := by gcongr
      _ = 8*((j+1)*j.centralBinom^2) := by ring
      _ ≤ 8*16^j := Nat.mul_le_mul_left _ (central_square_bound j)
      _ = 2*4^(2*j+1) := by rw [pow_succ, pow_mul]; norm_num; ring

theorem binomial_atom_le (n k : ℕ) :
    (n.choose k:ℝ)/(2:ℝ)^n ≤ Real.sqrt (2/(n+1:ℝ)) := by
  have hs : ((n:ℝ)+1)*(n.choose k:ℝ)^2 ≤ 2*(4:ℝ)^n := by
    exact_mod_cast binomial_square_bound n k
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).2
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < ((2:ℝ)^n)^2)]
  rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
  norm_num1
  nlinarith

/-- At most two translates of a half-open unit interval on a half-integer lattice cover a point. -/
theorem translates_card (a x : ℝ) (s : Finset ℕ) :
    (s.filter (fun j : ℕ => x ∈ Set.Ico (a+j/2:ℝ) (a+j/2+1:ℝ))).card ≤ 2 := by
  classical
  let good := s.filter (fun j : ℕ => x ∈ Set.Ico (a+j/2:ℝ) (a+j/2+1:ℝ))
  change good.card ≤ 2
  by_cases hg : good.Nonempty
  · let d := good.min' hg
    have hd : d ∈ good := good.min'_mem _
    have hu := (Finset.mem_filter.mp hd).2.2
    have hsub : good ⊆ Finset.Icc d (d+1) := by
      intro j hj
      have hlo := (Finset.mem_filter.mp hj).2.1
      have hlt : (j:ℝ) < d+2 := by linarith
      have hlt' : j < d+2 := by exact_mod_cast hlt
      exact Finset.mem_Icc.mpr ⟨good.min'_le _ hj, by omega⟩
    exact (Finset.card_le_card hsub).trans (by simp; omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hg]

/-- The density of the binomial mixture of unit uniforms, with an arbitrary common shift. -/
noncomputable def binomialDensity (n : ℕ) (a x : ℝ) : ℝ :=
  ∑ j ∈ range (n+1), if x ∈ Ico (a+j/2:ℝ) (a+j/2+1:ℝ) then (n.choose j:ℝ)/(2:ℝ)^n else 0

theorem binomialDensity_le (n : ℕ) (a x : ℝ) :
    binomialDensity n a x ≤ Real.sqrt (8/(n+1:ℝ)) := by
  classical
  let good := (range (n+1)).filter (fun j : ℕ => x ∈ Set.Ico (a+j/2:ℝ) (a+j/2+1:ℝ))
  have hc : (good.card:ℝ) ≤ 2 := by exact_mod_cast translates_card a x (range (n+1))
  calc
    _ = ∑ j ∈ good, (n.choose j:ℝ)/(2:ℝ)^n := by
      simp [binomialDensity,good,Finset.sum_ite]
    _ ≤ ∑ _j ∈ good, Real.sqrt (2/(n+1:ℝ)) :=
      Finset.sum_le_sum (fun j _ => binomial_atom_le n j)
    _ = (good.card:ℝ)*Real.sqrt (2/(n+1:ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ 2*Real.sqrt (2/(n+1:ℝ)) := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
    _ = _ := by
      rw [show (8/(n+1:ℝ)) = 4*(2/(n+1:ℝ)) by ring, Real.sqrt_mul (by norm_num : 0≤(4:ℝ))]
      norm_num

end SubsetDensity
end

section
open Finset Set MeasureTheory
open scoped ENNReal

namespace SubsetDensity

variable {ι : Type*}

def cube (ι : Type*) (a : ℝ) : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Ico 0 a

theorem mem_cube {a : ℝ} {x : ι → ℝ} :
    x ∈ cube ι a ↔ ∀ i, 0 ≤ x i ∧ x i < a := by simp [cube, Set.mem_pi]

theorem cube_measurable [Fintype ι] (a : ℝ) : MeasurableSet (cube ι a) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)

variable [DecidableEq ι]

noncomputable def halfShift (s : Finset ι) (i : ι) : ℝ := if i ∈ s then 1/2 else 0

def cell (s : Finset ι) : Set (ι → ℝ) :=
  (fun x => x - halfShift s) ⁻¹' cube ι (1/2)

theorem cell_measurable [Fintype ι] (s : Finset ι) : MeasurableSet (cell s) :=
  (cube_measurable _).preimage (measurable_id.sub_const _)

theorem mem_cell {x : ι → ℝ} {s : Finset ι} :
    x ∈ cell s ↔ ∀ i, 0 ≤ x i - halfShift s i ∧ x i - halfShift s i < 1/2 := by
  exact mem_cube

theorem cell_code {s : Finset ι} {x : ι → ℝ} (hx : x ∈ cell s) (i : ι) :
    i ∈ s ↔ 1/2 ≤ x i := by
  have h := mem_cell.mp hx i
  by_cases hi : i ∈ s <;> simp [halfShift, hi] at * <;> linarith

theorem cells_disjoint : Pairwise (fun s t : Finset ι => Disjoint (cell s) (cell t)) := by
  intro s t h
  rw [Set.disjoint_left]
  intro x hs ht
  exact h (Finset.ext fun i => (cell_code hs i).trans (cell_code ht i).symm)

variable [Fintype ι]

theorem cells_partition : cube ι 1 = ⋃ s : Finset ι, cell s := by
  classical
  ext x
  rw [Set.mem_iUnion, mem_cube]
  constructor
  · intro hx
    refine ⟨Finset.univ.filter (fun i => 1/2 ≤ x i), mem_cell.mpr fun i => ?_⟩
    have h := hx i
    simp only [halfShift, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : 1/2 ≤ x i <;> simp only [hi, if_true, if_false] <;> constructor <;> linarith
  · rintro ⟨s, hs⟩ i
    have h := mem_cell.mp hs i
    by_cases hi : i ∈ s <;> simp [halfShift, hi] at h <;> constructor <;> linarith

theorem split_cube (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in cube ι 1, f x =
      ∫⁻ y in cube ι (1/2), ∑ s : Finset ι, f (y + halfShift s) := by
  rw [cells_partition, lintegral_iUnion cell_measurable cells_disjoint, tsum_fintype]
  rw [lintegral_finsetSum (f := fun s y => f (y + halfShift s)) _
    (fun s _ => hf.comp (measurable_id.add_const (halfShift s)))]
  apply Finset.sum_congr rfl
  intro s _
  have heq : (fun y => y + halfShift s) ⁻¹' cell s = cube ι (1/2) := by
    ext y
    simp [cell]
  have h := (measurePreserving_add_right volume (halfShift s)).setLIntegral_comp_preimage
    (cell_measurable s) hf
  rw [heq] at h
  exact h.symm

noncomputable def window (x a : ℝ) : ℝ := if x ∈ Ico a (a+1) then 1 else 0

theorem sum_halfShift (s : Finset ι) : ∑ i, halfShift s i = s.card/2 := by
  simp [halfShift, div_eq_mul_inv]

omit [DecidableEq ι] in
theorem count_windows (a x : ℝ) :
    ∑ s : Finset ι, window x (a + s.card/2) =
      2^(Fintype.card ι) * binomialDensity (Fintype.card ι) a x := by
  classical
  have h := Finset.sum_powerset_apply_card (fun k => window x (a+k/2))
    (x := (Finset.univ : Finset ι))
  simp only [Finset.powerset_univ, Finset.card_univ] at h
  rw [h, binomialDensity, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : x ∈ Ico (a+k/2) (a+k/2+1) <;> simp [window, hk, nsmul_eq_mul]
  field_simp

noncomputable def cubeDensity (ι : Type*) [Fintype ι] (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in cube ι 1, ENNReal.ofReal (window x (∑ i, y i))

theorem window_measurable : Measurable (fun p : ℝ × ℝ => window p.1 p.2) := by
  unfold window
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_le measurable_snd measurable_fst).inter
    (measurableSet_lt measurable_fst (measurable_snd.add_const 1))

theorem cubeDensity_le (x : ℝ) :
    cubeDensity ι x ≤ ENNReal.ofReal (Real.sqrt (8/(Fintype.card ι+1:ℝ))) := by
  classical
  have hsum : Measurable (fun y : ι → ℝ => ∑ i, y i) := by fun_prop
  have hm : Measurable (fun y : ι → ℝ => ENNReal.ofReal (window x (∑ i, y i))) :=
    ENNReal.measurable_ofReal.comp (window_measurable.comp (measurable_const.prodMk hsum))
  unfold cubeDensity
  rw [split_cube _ hm]
  let N := Fintype.card ι
  let C := Real.sqrt (8/(N+1:ℝ))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  calc
    _ ≤ ∫⁻ _y in cube ι (1/2), ENNReal.ofReal ((2:ℝ)^N * C) := by
      apply lintegral_mono
      intro y
      simp only [Pi.add_apply, Finset.sum_add_distrib, sum_halfShift]
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · apply ENNReal.ofReal_le_ofReal
        rw [count_windows]
        exact mul_le_mul_of_nonneg_left (binomialDensity_le _ _ _) (by positivity)
      · intro s _
        unfold window
        split <;> norm_num
    _ = ENNReal.ofReal C := by
      rw [setLIntegral_const]
      have vol : volume (cube ι (1/2)) = ENNReal.ofReal ((1/2:ℝ)^N) := by
        simp [cube, Real.volume_pi_Ico, N, ENNReal.inv_pow]
      rw [vol, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hC)]
      congr 1
      simp [mul_comm]

theorem add_uniform_kernel (a : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ u in Ico (0:ℝ) 1, f (a+u) =
      ∫⁻ x, f x * ENNReal.ofReal (window x a) := by
  have pre : (fun u : ℝ => u+a) ⁻¹' Set.Ico a (a+1) = Set.Ico 0 1 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ico]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hp := (measurePreserving_add_right volume a).setLIntegral_comp_preimage
    (measurableSet_Ico : MeasurableSet (Set.Ico a (a+1))) hf
  rw [pre] at hp
  calc
    _ = ∫⁻ u in Ico (0:ℝ) 1, f (u+a) := by simp [add_comm]
    _ = ∫⁻ u in Ico a (a+1), f u := hp
    _ = ∫⁻ u, (Ico a (a+1)).indicator f u := (lintegral_indicator measurableSet_Ico _).symm
    _ = _ := by
      apply lintegral_congr
      intro u
      by_cases hu : u ∈ Ico a (a+1) <;> simp [Set.indicator, window, hu]

omit [DecidableEq ι] in
variable (ι) in
theorem sum_cube_test (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y in cube ι 1, ∫⁻ u in Ico (0:ℝ) 1, f ((∑ i, y i)+u) =
      ∫⁻ x, f x * cubeDensity ι x := by
  have hm : Measurable (fun p : (ι → ℝ) × ℝ => ∑ i, p.1 i) := by fun_prop
  have hw : Measurable (fun p : (ι → ℝ) × ℝ => ENNReal.ofReal (window p.2 (∑ i, p.1 i))) :=
    ENNReal.measurable_ofReal.comp (window_measurable.comp (measurable_snd.prodMk hm))
  calc
    _ = ∫⁻ y in cube ι 1, ∫⁻ x, f x * ENNReal.ofReal (window x (∑ i, y i)) :=
      lintegral_congr fun y => add_uniform_kernel _ _ hf
    _ = ∫⁻ x, ∫⁻ y in cube ι 1, f x * ENNReal.ofReal (window x (∑ i, y i)) :=
      lintegral_lintegral_swap (f := fun (y : ι → ℝ) (x : ℝ) =>
        f x * ENNReal.ofReal (window x (∑ i, y i))) ((hf.comp measurable_snd).mul hw).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro x
      have hsum : Measurable (fun y : ι → ℝ => ∑ i, y i) := by fun_prop
      exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
        (window_measurable.comp (measurable_const.prodMk hsum)))

variable (ι) in
theorem sum_cube_test_le (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y in cube ι 1, ∫⁻ u in Ico (0:ℝ) 1, f ((∑ i, y i)+u) ≤
      (∫⁻ x, f x) * ENNReal.ofReal (Real.sqrt (8/(Fintype.card ι+1:ℝ))) := by
  rw [sum_cube_test ι f hf, ← lintegral_mul_const _ hf]
  exact lintegral_mono (fun x => mul_le_mul_right (cubeDensity_le (ι := ι) x) _)

end SubsetDensity
end

section
open Finset Set MeasureTheory
open scoped ENNReal

namespace SubsetDensity

theorem fin_sum_test_le (n : ℕ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in cube (Fin (n+1)) 1, f (∑ i, x i) ≤
      (∫⁻ z, f z) * ENNReal.ofReal (Real.sqrt (8/(n+1:ℝ))) := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  let g := fun p : ℝ × (Fin n → ℝ) => f ((∑ i, p.2 i)+p.1)
  have hg : Measurable g := by dsimp [g]; fun_prop
  have E₀ (x : Fin (n+1) → ℝ) : (E x).1 = x 0 := rfl
  have E₁ (x : Fin (n+1) → ℝ) (i : Fin n) : (E x).2 i = x i.succ := by
    change x ((0 : Fin (n+1)).succAbove i) = _
    simp
  have pre : E ⁻¹' ((Set.Ico (0:ℝ) 1) ×ˢ cube (Fin n) 1) = cube (Fin (n+1)) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ico, mem_cube, E₀, E₁,
      Fin.forall_fin_succ]
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)
    |>.setLIntegral_comp_preimage (s := (Set.Ico (0:ℝ) 1) ×ˢ cube (Fin n) 1)
      (measurableSet_Ico.prod (cube_measurable (ι := Fin n) 1)) hg
  change (∫⁻ x in E ⁻¹' _, g (E x)) = _ at h
  rw [pre] at h
  calc
    _ = ∫⁻ x in cube (Fin (n+1)) 1, g (E x) := by
      apply lintegral_congr
      intro x
      simp only [g, E₀, E₁, Fin.sum_univ_succ, add_comm]
    _ = ∫⁻ p in (Set.Ico (0:ℝ) 1) ×ˢ cube (Fin n) 1, g p := h
    _ = ∫⁻ y in cube (Fin n) 1, ∫⁻ u in Set.Ico (0:ℝ) 1, f ((∑ i, y i)+u) :=
      setLIntegral_prod_symm g hg.aemeasurable
    _ ≤ _ := by simpa using sum_cube_test_le (Fin n) f hf

variable {ι : Type*} [Fintype ι]

theorem unsigned_test_le [Nonempty ι] (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in cube ι 1, f (∑ i, x i) ≤
      (∫⁻ z, f z) * ENNReal.ofReal (Real.sqrt (8/(Fintype.card ι:ℝ))) := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e : ι ≃ Fin (n+1) := Fintype.equivFinOfCardEq hn
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => ℝ) e
  have he (x : ι → ℝ) (i : ι) : E x (e i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (n+1) => ℝ) e x i
  have pre : E ⁻¹' cube (Fin (n+1)) 1 = cube ι 1 := by
    ext x
    simp only [Set.mem_preimage, mem_cube]
    constructor
    · intro h i
      simpa only [he] using h (e i)
    · intro h j
      obtain ⟨i, rfl⟩ := e.surjective j
      simpa only [he] using h i
  have hm : Measurable (fun x : Fin (n+1) → ℝ => f (∑ i, x i)) := by fun_prop
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin (n+1) => ℝ) e)
    |>.setLIntegral_comp_preimage (cube_measurable (ι := Fin (n+1)) 1) hm
  change (∫⁻ x in E ⁻¹' _, f (∑ i, E x i)) = _ at h
  rw [pre] at h
  calc
    _ = ∫⁻ x in cube ι 1, f (∑ i, E x i) := by
      apply lintegral_congr
      intro x
      congr 1
      simpa only [he] using e.sum_comp (fun i => E x i)
    _ = _ := h
    _ ≤ _ := by simpa [hn] using fin_sum_test_le n f hf

def closedCube (ι : Type*) : Set (ι → ℝ) := Set.Icc 0 1

theorem cube_ae_closed : cube ι 1 =ᵐ[volume] closedCube ι :=
  Measure.univ_pi_Ico_ae_eq_Icc

variable [DecidableEq ι]

def reflectCoords (s : Finset ι) (x : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ s then 1-x i else x i

def signedSum (s : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ i, if i ∈ s then -x i else x i

theorem reflect_preserving (s : Finset ι) : MeasurePreserving (reflectCoords s) volume volume := by
  apply measurePreserving_pi (fun _ => (volume : Measure ℝ)) (fun _ => (volume : Measure ℝ))
    (f := fun i a => if i ∈ s then 1-a else a)
  intro i
  by_cases hi : i ∈ s
  · simpa only [hi, if_true] using (volume : Measure ℝ).measurePreserving_sub_left 1
  · simp only [hi, if_false]
    exact ⟨measurable_id, Measure.map_id⟩

omit [Fintype ι] in
theorem reflect_closed (s : Finset ι) : reflectCoords s ⁻¹' closedCube ι = closedCube ι := by
  ext x
  change ((∀ i, 0 ≤ reflectCoords s x i) ∧ (∀ i, reflectCoords s x i ≤ 1)) ↔
    (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1)
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor <;> intro i <;> specialize h₁ i <;> specialize h₂ i <;>
      by_cases hi : i ∈ s <;> simp [reflectCoords, hi] at * <;> linarith
  · rintro ⟨h₁,h₂⟩
    constructor <;> intro i <;> specialize h₁ i <;> specialize h₂ i <;>
      by_cases hi : i ∈ s <;> simp [reflectCoords, hi] at * <;> linarith

theorem reflect_sum (s : Finset ι) (x : ι → ℝ) :
    (∑ i, reflectCoords s x i) - s.card = signedSum s x := by
  have h (i : ι) : reflectCoords s x i =
      (if i ∈ s then (1:ℝ) else 0) + (if i ∈ s then -x i else x i) := by
    by_cases hi : i ∈ s <;> simp [reflectCoords, hi, sub_eq_add_neg]
  simp_rw [h]
  simp [Finset.sum_add_distrib, signedSum]

theorem signed_test_le [Nonempty ι] (s : Finset ι) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in closedCube ι, f (signedSum s x) ≤
      (∫⁻ z, f z) * ENNReal.ofReal (Real.sqrt (8/(Fintype.card ι:ℝ))) := by
  let g := fun a : ℝ => f (a-s.card)
  have hg : Measurable g := hf.comp (measurable_id.sub_const _)
  have hgSum : Measurable (fun x : ι → ℝ => g (∑ i, x i)) := by fun_prop
  have h := (reflect_preserving s).setLIntegral_comp_preimage
    (s := closedCube ι) measurableSet_Icc hgSum
  rw [reflect_closed] at h
  have trans : ∫⁻ a, g a = ∫⁻ a, f a := by
    simpa [g, sub_eq_add_neg] using (measurePreserving_add_right volume (-(s.card:ℝ))).lintegral_comp hf
  calc
    _ = ∫⁻ x in closedCube ι, g (∑ i, reflectCoords s x i) := by
      simp only [g, reflect_sum]
    _ = ∫⁻ x in closedCube ι, g (∑ i, x i) := h
    _ = ∫⁻ x in cube ι 1, g (∑ i, x i) := by rw [Measure.restrict_congr_set cube_ae_closed]
    _ ≤ _ := (unsigned_test_le g hg).trans_eq (by rw [trans])

theorem signed_sum_map_le [Nonempty ι] (s : Finset ι) :
    (volume.restrict (closedCube ι)).map (signedSum s) ≤
      ENNReal.ofReal (Real.sqrt (8/(Fintype.card ι:ℝ))) • (volume : Measure ℝ) := by
  apply Measure.le_iff.mpr
  intro A hA
  have hs : Measurable (signedSum s) := by
    unfold signedSum
    apply Finset.measurable_fun_sum
    intro i _
    by_cases hi : i ∈ s <;> simp only [hi, if_true, if_false] <;> fun_prop
  have h := signed_test_le s (A.indicator 1) (measurable_const.indicator hA)
  rw [lintegral_indicator_one hA] at h
  rw [Measure.map_apply hs hA, Measure.smul_apply, smul_eq_mul, mul_comm]
  simpa only [← Set.indicator_comp_right, Function.comp_def, Pi.one_apply,
    lintegral_indicator_fun_one (hs hA)] using h

omit [DecidableEq ι] in
theorem signed_sum_map_le_pred [Nonempty ι] (P : ι → Prop) [DecidablePred P] :
    (volume.restrict (Set.Icc (0:ι → ℝ) 1)).map
      (fun x => ∑ i, if P i then x i else -x i) ≤
      ENNReal.ofReal (Real.sqrt (8/(Fintype.card ι:ℝ))) • (volume : Measure ℝ) := by
  classical
  let negs := Finset.univ.filter (fun i => ¬ P i)
  have heq : signedSum negs = (fun x : ι → ℝ => ∑ i, if P i then x i else -x i) := by
    funext x
    unfold signedSum
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : P i <;> simp [negs, hi]
  rw [← heq]
  exact signed_sum_map_le negs

end SubsetDensity
end

section
open Finset

namespace SubsetDensity

/-- The two conditional signed-sum blocks have sizes j-v and j+v, and both
are nonempty for a third set of the same cardinality. -/
theorem block_cardinals {k j : ℕ} (s t u : Finset (Fin k))
    (hs : s.card = j) (ht : t.card = j) (hu : u.card = j)
    (hus : u ≠ s) (hut : u ≠ t) :
    let a := (t ∩ u) ∪ (s \ u)
    let b := (t \ u) ∪ (s ∩ u)
    let v := SubsetProfile.imbalance s t u
    a.Nonempty ∧ b.Nonempty ∧ (a.card:ℝ) = j-v ∧ (b.card:ℝ) = j+v := by
  dsimp only
  have hsa : (s \ u).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun h => hus (eq_of_subset_of_card_le h (by omega)).symm)
  have htb : (t \ u).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun h => hut (eq_of_subset_of_card_le h (by omega)).symm)
  refine ⟨hsa.mono Finset.subset_union_right, htb.mono Finset.subset_union_left, ?_, ?_⟩
  · have hd : Disjoint (t ∩ u) (s \ u) := Finset.disjoint_left.mpr
      (fun i hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).2)
    have card : ((s \ u).card:ℝ) + (s ∩ u).card = j := by
      exact_mod_cast (card_sdiff_add_card_inter s u).trans hs
    rw [card_union_of_disjoint hd, Nat.cast_add, SubsetProfile.imbalance]
    linarith
  · have hd : Disjoint (t \ u) (s ∩ u) := Finset.disjoint_left.mpr
      (fun i hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp hj).2)
    have card : ((t \ u).card:ℝ) + (t ∩ u).card = j := by
      exact_mod_cast (card_sdiff_add_card_inter t u).trans ht
    rw [card_union_of_disjoint hd, Nat.cast_add, SubsetProfile.imbalance]
    linarith

/-- The product of the two one-dimensional density bounds times one
oriented triangle's area, with its constant expressed through the overlap. -/
theorem block_constants {k j : ℕ} (s t u : Finset (Fin k))
    (hs : s.card = j) (ht : t.card = j) (hu : u.card = j)
    (hus : u ≠ s) (hut : u ≠ t) (h : ℝ) :
    let a := (t ∩ u) ∪ (s \ u)
    let b := (t \ u) ∪ (s ∩ u)
    let v := SubsetProfile.imbalance s t u
    a.Nonempty ∧ b.Nonempty ∧
      Real.sqrt (8/(a.card:ℝ)) * Real.sqrt (8/(b.card:ℝ)) * (h^2/2) =
        4*h^2 / Real.sqrt ((j:ℝ)^2 - v^2) := by
  let a := (t ∩ u) ∪ (s \ u)
  let b := (t \ u) ∪ (s ∩ u)
  let v := SubsetProfile.imbalance s t u
  obtain ⟨ha, hb, ca, cb⟩ := block_cardinals s t u hs ht hu hus hut
  refine ⟨ha, hb, ?_⟩
  change Real.sqrt (8/(a.card:ℝ)) * Real.sqrt (8/(b.card:ℝ)) * (h^2/2) =
    4*h^2 / Real.sqrt ((j:ℝ)^2-v^2)
  have prod : (a.card:ℝ) * (b.card:ℝ) = (j:ℝ)^2-v^2 := by rw [ca, cb]; ring
  rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, prod, Real.sqrt_div (by norm_num)]
  norm_num
  ring

end SubsetDensity
end

section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SubsetCube

noncomputable def unitLaw : Measure ℝ := volume.restrict (Icc 0 1)
instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw, Real.volume_Icc]⟩

noncomputable def cubeLaw (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => unitLaw)
instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (cubeLaw ι) := by
  unfold cubeLaw
  infer_instance

theorem cube_eq (ι : Type*) [Fintype ι] :
    volume.restrict (Icc (0 : ι → ℝ) 1) = cubeLaw ι := by
  rw [volume_pi, ← pi_univ_Icc, Measure.restrict_pi_pi]
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem proj_law (s : Finset ι) :
    MeasurePreserving (fun (x : ι → ℝ) (i : s) => x i) (cubeLaw ι) (cubeLaw s) := by
  unfold cubeLaw
  convert! measurePreserving_fst.comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => unitLaw) (· ∈ s)) using 1
  congr 1
  exact Subsingleton.elim _ _

omit [DecidableEq ι] in
theorem eval_indep : iIndepFun (fun (i : ι) (x : ι → ℝ) => x i) (cubeLaw ι) :=
  iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

omit [DecidableEq ι] in
theorem proj_indep (s t : Finset ι) (hst : Disjoint s t) :
    IndepFun (fun (x : ι → ℝ) (i : s) => x i)
      (fun (x : ι → ℝ) (i : t) => x i) (cubeLaw ι) :=
  eval_indep.indepFun_finset s t hst (fun i => measurable_pi_apply i)

end SubsetCube
end

section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SubsetCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def liftBlock (s : Finset ι) {E : Type*} (f : (s → ℝ) → E) (x : ι → ℝ) : E :=
  f (fun i => x i)

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_liftBlock (s : Finset ι) {E : Type*} [MeasurableSpace E]
    {f : (s → ℝ) → E} (hf : Measurable f) : Measurable (liftBlock s f) :=
  hf.comp (measurable_pi_lambda _ fun i => measurable_pi_apply (i : ι))

theorem map_liftBlock (s : Finset ι) {E : Type*} [MeasurableSpace E]
    {f : (s → ℝ) → E} (hf : Measurable f) :
    (cubeLaw ι).map (liftBlock s f) = (cubeLaw s).map f := by
  rw [← (proj_law s).map_eq, Measure.map_map hf (proj_law s).measurable]
  rfl

theorem pair_blocks (s t : Finset ι) (hst : Disjoint s t)
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {f : (s → ℝ) → E} {g : (t → ℝ) → F} (hf : Measurable f) (hg : Measurable g) :
    (cubeLaw ι).map (fun x => (liftBlock s f x, liftBlock t g x)) =
      ((cubeLaw s).map f).prod ((cubeLaw t).map g) := by
  have h : IndepFun (liftBlock s f) (liftBlock t g) (cubeLaw ι) :=
    (proj_indep s t hst).comp hf hg
  rw [h.map_prod_eq_prod_map_map (measurable_liftBlock s hf).aemeasurable
    (measurable_liftBlock t hg).aemeasurable, map_liftBlock s hf, map_liftBlock t hg]

theorem triple_blocks (r s t : Finset ι) (hr : Disjoint r (s ∪ t)) (hst : Disjoint s t)
    {f : (r → ℝ) → ℝ} {g : (s → ℝ) → ℝ} {q : (t → ℝ) → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hq : Measurable q) :
    (cubeLaw ι).map (fun x => (liftBlock r f x, liftBlock s g x, liftBlock t q x)) =
      ((cubeLaw r).map f).prod (((cubeLaw s).map g).prod ((cubeLaw t).map q)) := by
  let join : ((s ∪ t : Finset ι) → ℝ) → ℝ × ℝ := fun x =>
    (g (fun i => x ⟨i, Finset.mem_union_left _ i.property⟩),
     q (fun i => x ⟨i, Finset.mem_union_right _ i.property⟩))
  have hm : Measurable join := by
    apply Measurable.prodMk
    · exact hg.comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)
    · exact hq.comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)
  change (cubeLaw ι).map (fun x => (liftBlock r f x, liftBlock (s ∪ t) join x)) = _
  rw [pair_blocks _ _ hr hf hm, ← map_liftBlock _ hm]
  rw [← pair_blocks s t hst hg hq]
  rfl

def signedValue (s : Finset ι) (P : ι → Prop) [DecidablePred P] (x : s → ℝ) : ℝ :=
  ∑ i : s, if P i then x i else - x i

omit [Fintype ι] [DecidableEq ι] in
theorem signedValue_meas (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    Measurable (signedValue s P) := by
  unfold signedValue
  apply Finset.measurable_sum
  intro i _
  split <;> fun_prop

omit [Fintype ι] in
theorem signed_on_union (p n : Finset ι) (hd : Disjoint p n) (x : ι → ℝ) :
    liftBlock (p ∪ n) (signedValue _ (· ∈ p)) x = (∑ i ∈ p, x i) - ∑ i ∈ n, x i := by
  unfold liftBlock signedValue
  rw [← Finset.attach_eq_univ, Finset.sum_attach (p ∪ n) (fun i => if i ∈ p then x i else -x i),
    Finset.sum_union hd]
  have h₁ : (∑ i ∈ p, if i ∈ p then x i else -x i) = ∑ i ∈ p, x i :=
    Finset.sum_congr rfl fun i hi => if_pos hi
  have h₂ : (∑ i ∈ n, if i ∈ p then x i else -x i) = ∑ i ∈ n, -x i :=
    Finset.sum_congr rfl fun i hi => if_neg (fun hip => Finset.disjoint_left.mp hd hip hi)
  rw [h₁, h₂, Finset.sum_neg_distrib, sub_eq_add_neg]

end SubsetCube
end

section
open Finset MeasureTheory OMA.S_mo_512617

namespace SubsetAggregate

abbrev sets (k j : ℕ) := SubsetProfile.samples k j
abbrev Pair (k : ℕ) := Finset (Fin k) × Finset (Fin k)
noncomputable abbrev law (k : ℕ) : Measure (Sample k) :=
  volume.restrict (Set.Icc 0 1)
noncomputable abbrev width (k j : ℕ) : ℝ := Real.sqrt j / (32 * k.choose j)

def pairs (k j : ℕ) : Finset (Pair k) :=
  ((sets k j).product (sets k j)).filter (fun p => Disjoint p.1 p.2)

theorem card_pairs (k j : ℕ) : (pairs k j).card = k.choose j * (k-j).choose j := by
  classical
  have h (s : Finset (Fin k)) (hs : s ∈ sets k j) :
      ((sets k j).filter (Disjoint s)).card = (k-j).choose j := by
    have eq : (sets k j).filter (Disjoint s) = sᶜ.powersetCard j := by
      ext t
      simp [sets, SubsetProfile.samples, Finset.subset_compl_iff_disjoint_left, and_comm]
    rw [eq, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
      (Finset.mem_powersetCard.mp hs).2]
  calc
    (pairs k j).card = ∑ p ∈ (sets k j).product (sets k j),
        if Disjoint p.1 p.2 then (1 : ℕ) else 0 := (Finset.sum_boole _ _).symm
    _ = ∑ s ∈ sets k j, ∑ t ∈ sets k j, if Disjoint s t then (1 : ℕ) else 0 :=
      Finset.sum_product (sets k j) (sets k j) _
    _ = _ := ?_
  calc
    _ = ∑ s ∈ sets k j, (k-j).choose j := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.sum_boole, h s hs]
      rfl
    _ = _ := by simp [sets, SubsetProfile.samples]

def pairEvent {k : ℕ} (p : Pair k) (h : ℝ) : Set (Sample k) :=
  {x | subsetSum x p.1 < subsetSum x p.2 ∧ subsetSum x p.2 - subsetSum x p.1 ≤ h}

def tripleEvent {k : ℕ} (p : Pair k) (u : Finset (Fin k)) (h : ℝ) : Set (Sample k) :=
  {x | subsetSum x p.1 < subsetSum x u ∧ subsetSum x u < subsetSum x p.2 ∧
    subsetSum x p.2 - subsetSum x p.1 ≤ h}

def badEvent {k : ℕ} (j : ℕ) (p : Pair k) (h : ℝ) : Set (Sample k) :=
  {x | x ∈ pairEvent p h ∧
    ∃ u ∈ sets k j, subsetSum x p.1 < subsetSum x u ∧ subsetSum x u < subsetSum x p.2}

private lemma sum_meas {k : ℕ} (s : Finset (Fin k)) : Measurable (fun x : Sample k => subsetSum x s) := by
  unfold OMA.S_mo_512617.subsetSum
  fun_prop

private lemma pair_meas {k : ℕ} (p : Pair k) (h : ℝ) : MeasurableSet (pairEvent p h) :=
  (measurableSet_lt (sum_meas _) (sum_meas _)).inter
    (measurableSet_le ((sum_meas _).sub (sum_meas _)) measurable_const)

private lemma triple_meas {k : ℕ} (p : Pair k) (u : Finset (Fin k)) (h : ℝ) :
    MeasurableSet (tripleEvent p u h) :=
  (measurableSet_lt (sum_meas _) (sum_meas _)).inter
    ((measurableSet_lt (sum_meas _) (sum_meas _)).inter
      (measurableSet_le ((sum_meas _).sub (sum_meas _)) measurable_const))

theorem badEvent_union {k : ℕ} (j : ℕ) (p : Pair k) (h : ℝ) :
    badEvent j p h = ⋃ u ∈ (sets k j).filter (fun u => u ≠ p.1 ∧ u ≠ p.2), tripleEvent p u h := by
  ext x
  simp only [badEvent, pairEvent, tripleEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, hg⟩, u, hu, hsu, hut⟩
    exact ⟨u, ⟨hu, fun eq => lt_irrefl _ (eq ▸ hsu), fun eq => lt_irrefl _ (eq ▸ hut)⟩,
      hsu, hut, hg⟩
  · rintro ⟨u, ⟨hu, _, _⟩, hsu, hut, hg⟩
    exact ⟨⟨hsu.trans hut, hg⟩, u, hu, hsu, hut⟩

private lemma bad_meas {k : ℕ} (j : ℕ) (p : Pair k) (h : ℝ) : MeasurableSet (badEvent j p h) := by
  rw [badEvent_union]
  exact Finset.measurableSet_biUnion _ (fun u _ => triple_meas p u h)

open scoped Classical in
private lemma integral_count {k j : ℕ} (E : Pair k → Set (Sample k))
    (hm : ∀ p, MeasurableSet (E p)) :
    (∫ x in Set.Icc (0 : Sample k) 1,
      ∑ p ∈ (sets k j).product (sets k j),
        if Disjoint p.1 p.2 ∧ x ∈ E p then (1 : ℝ) else 0) =
      ∑ p ∈ pairs k j, (law k).real (E p) := by
  classical
  have : IsFiniteMeasure (law k) := (isFiniteMeasure_restrict).2 isCompact_Icc.measure_ne_top
  have heq (x : Sample k) :
      (∑ p ∈ (sets k j).product (sets k j),
        if Disjoint p.1 p.2 ∧ x ∈ E p then (1 : ℝ) else 0) =
      ∑ p ∈ pairs k j, (E p).indicator (fun _ => (1 : ℝ)) x := by
    rw [pairs, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hd : Disjoint p.1 p.2 <;> by_cases hx : x ∈ E p <;> simp [hd, hx]
  simp_rw [heq]
  change (∫ x, ∑ p ∈ pairs k j, (E p).indicator (fun _ => (1 : ℝ)) x ∂law k) = _
  rw [integral_finsetSum _ (fun p _ => (integrable_const (1 : ℝ)).indicator (hm p))]
  exact Finset.sum_congr rfl (fun p _ => integral_indicator_one (hm p))

def H1 : Prop := by
  classical
  exact ∀ k j : ℕ, 1 ≤ j → 2*j ≤ k →
    let sets := (Finset.univ : Finset (Fin k)).powersetCard j
    let near := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
      Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧
        subsetSum x p.2 - subsetSum x p.1 ≤ Real.sqrt j / (32 * k.choose j)
    let count := fun (e : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop) (x : Sample k) =>
      ∑ p ∈ sets.product sets, if e p x then (1:ℝ) else 0
    5 * ((k-j).choose j : ℝ) / 384 ≤ ∫ x in Set.Icc (0 : Sample k) 1, count near x

def H2 : Prop := by
  classical
  exact ∀ k j : ℕ, 1 ≤ j → 2*j ≤ k →
    let sets := (Finset.univ : Finset (Fin k)).powersetCard j
    let near := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
      Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧
        subsetSum x p.2 - subsetSum x p.1 ≤ Real.sqrt j / (32 * k.choose j)
    let between := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
      ∃ u ∈ sets, subsetSum x p.1 < subsetSum x u ∧ subsetSum x u < subsetSum x p.2
    let count := fun (e : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop) (x : Sample k) =>
      ∑ p ∈ sets.product sets, if e p x then (1:ℝ) else 0
    (∫ x in Set.Icc (0 : Sample k) 1, count (fun p y => near p y ∧ between p y) x)
      ≤ ((k-j).choose j : ℝ) / 128

theorem H1_of_pair (hsmall : ∀ k j : ℕ, 1 ≤ j → 2*j ≤ k → ∀ s ∈ sets k j, ∀ t ∈ sets k j,
    Disjoint s t → 5 * width k j / (12 * Real.sqrt j) ≤
      (law k).real (pairEvent (s,t) (width k j))) : H1 := by
  classical
  intro k j hj hk
  dsimp only
  calc
    _ ≤ ∑ p ∈ pairs k j, (law k).real (pairEvent p (width k j)) := ?_
    _ = _ := by
      rw [← integral_count _ (fun p => pair_meas p (width k j))]
      apply integral_congr_ae
      filter_upwards with x
      apply Finset.sum_congr rfl
      intro p _
      simp [pairEvent, width]
  have hp : 0 < (k.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j ≤ k)
  have hr : 0 < Real.sqrt j := Real.sqrt_pos.2 (by exact_mod_cast hj)
  calc
    _ = ∑ _p ∈ pairs k j, 5 * width k j / (12 * Real.sqrt j) := by
      simp [card_pairs, width, nsmul_eq_mul]
      field_simp
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p h
      obtain ⟨hp, hd⟩ := Finset.mem_filter.mp h
      exact hsmall k j hj hk p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2 hd

theorem H2_of_triple (hsmall : ∀ k j : ℕ, 1 ≤ j → 2*j ≤ k → ∀ s ∈ sets k j, ∀ t ∈ sets k j,
    Disjoint s t → ∀ u ∈ sets k j, u ≠ s → u ≠ t →
      (law k).real (tripleEvent (s,t) u (width k j)) ≤
        4 * width k j ^ 2 / Real.sqrt ((j:ℝ)^2 - SubsetProfile.imbalance s t u ^ 2)) : H2 := by
  classical
  intro k j hj hk
  dsimp only
  calc
    _ = ∑ p ∈ pairs k j, (law k).real (badEvent j p (width k j)) := by
      rw [← integral_count _ (fun p => bad_meas j p (width k j))]
      apply integral_congr_ae
      filter_upwards with x
      apply Finset.sum_congr rfl
      intro p _
      simp [badEvent, pairEvent, sets, SubsetProfile.samples, width, and_assoc]
    _ ≤ _ := ?_
  have inner (p : Pair k) (hp : p ∈ pairs k j) :
      (law k).real (badEvent j p (width k j)) ≤ 4 * width k j ^ 2 * (2*(k.choose j : ℝ)/j) := by
    obtain ⟨hp0, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hp0
    rw [badEvent_union]
    let us := (sets k j).filter (fun u => u ≠ p.1 ∧ u ≠ p.2)
    calc
      _ ≤ ∑ u ∈ us, (law k).real (tripleEvent p u (width k j)) :=
        measureReal_biUnion_finset_le us _
      _ ≤ ∑ u ∈ us, 4 * width k j ^ 2 *
          (1 / Real.sqrt ((j:ℝ)^2 - SubsetProfile.imbalance p.1 p.2 u ^ 2)) := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨hu0, hus, hut⟩ := Finset.mem_filter.mp hu
        simpa only [mul_one_div] using hsmall k j hj hk p.1 hs p.2 ht hd u hu0 hus hut
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact SubsetProfile.sum_inverse_sqrt_le hj hk p.1 p.2
          (Finset.mem_powersetCard.mp hs).2 (Finset.mem_powersetCard.mp ht).2 hd
  calc
    _ ≤ ∑ _p ∈ pairs k j, 4 * width k j ^ 2 * (2*(k.choose j : ℝ)/j) :=
      Finset.sum_le_sum inner
    _ = _ := by
      have hm : 0 < (k.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j ≤ k)
      have hj' : (0 : ℝ) < j := by exact_mod_cast hj
      simp [width, card_pairs, nsmul_eq_mul, div_pow, Real.sq_sqrt (Nat.cast_nonneg j)]
      field_simp
      ring

end SubsetAggregate
end

section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SubsetCube

variable {ι : Type*} [Fintype ι]

noncomputable def coordSum (x : ι → ℝ) : ℝ := ∑ i, x i

theorem measurable_coordSum : Measurable (coordSum (ι := ι)) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i

noncomputable def sumLaw (ι : Type*) [Fintype ι] : Measure ℝ :=
  (cubeLaw ι).map coordSum

instance : IsProbabilityMeasure (sumLaw ι) :=
  Measure.isProbabilityMeasure_map measurable_coordSum.aemeasurable

private lemma unit_id_memLp : MemLp (id : ℝ → ℝ) 2 unitLaw := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  exact ContinuousOn.integrableOn_Icc (by fun_prop)

private lemma unit_id_variance : variance id unitLaw = 1/12 := by
  rw [variance_eq_sub unit_id_memLp]
  change (∫ x : ℝ in Icc 0 1, x^2) - (∫ x : ℝ in Icc 0 1, x)^2 = 1/12
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_id, integral_pow]
  norm_num

theorem sumLaw_variance : variance id (sumLaw ι) = (Fintype.card ι : ℝ)/12 := by
  unfold sumLaw
  rw [variance_id_map measurable_coordSum.aemeasurable]
  have hv := variance_sum_pi (μ := fun _ : ι => unitLaw) (X := fun _ => id)
    (fun _ => unit_id_memLp)
  have hsum : (∑ i : ι, fun x : ι → ℝ => id (x i)) = coordSum := by
    ext x
    simp [coordSum, Finset.sum_apply]
  rw [hsum] at hv
  simpa only [cubeLaw, unit_id_variance, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, one_div, div_eq_mul_inv, one_mul] using hv

theorem sumLaw_memLp : MemLp (id : ℝ → ℝ) 2 (sumLaw ι) := by
  apply (memLp_map_measure_iff (by fun_prop) measurable_coordSum.aemeasurable).2
  apply memLp_finsetSum
  intro i _
  exact unit_id_memLp.comp_measurePreserving (measurePreserving_eval (fun _ : ι => unitLaw) i)

/-- Every level set of the sum is a proper affine hyperplane when there is a coordinate. -/
instance [Nonempty ι] : NullSingletonClass (sumLaw ι) where
  measure_singleton a := by
    classical
    let H : AffineSubspace ℝ (ι → ℝ) :=
      { carrier := {x | coordSum x = a}
        smul_vsub_vadd_mem' := by
          intro c x y z hx hy hz
          change (∑ i, x i) = a at hx
          change (∑ i, y i) = a at hy
          change (∑ i, z i) = a at hz
          change (∑ i, (c*(x i-y i)+z i)) = a
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hx, hy, hz]
          ring }
    have hp : H ≠ ⊤ := by
      intro he
      let j : ι := Classical.arbitrary ι
      have hm : (Pi.single j (a+1) : ι → ℝ) ∈ H := he ▸ AffineSubspace.mem_top _ _ _
      change (∑ i, Pi.single j (a+1) i) = a at hm
      rw [Fintype.sum_pi_single'] at hm
      linarith
    rw [sumLaw, Measure.map_apply measurable_coordSum (measurableSet_singleton _), ← cube_eq]
    apply Measure.absolutelyContinuous_restrict
    exact Measure.addHaar_affineSubspace volume H hp

theorem sumLaw_oriented_close [Nonempty ι] (h : ℝ) (hh : 0 < h)
    (hsize : h ≤ Real.sqrt (Fintype.card ι) / 32) :
    5*h/(12*Real.sqrt (Fintype.card ι)) ≤
      ((sumLaw ι).prod (sumLaw ι)).real {p : ℝ × ℝ | p.1 < p.2 ∧ p.2-p.1 ≤ h} := by
  let μ := sumLaw ι
  let m : ℝ := ∫ x : ℝ, id x ∂μ
  have hcard : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  apply SubsetSmallBall.iid_oriented_close μ m _ h (Real.sqrt_pos.2 hcard) hh hsize
  · exact (memLp_two_iff_integrable_sq (by fun_prop)).1
      (sumLaw_memLp.sub (memLp_const m))
  · change (∫ y : ℝ, (id y - ∫ x : ℝ, id x ∂sumLaw ι)^2 ∂sumLaw ι) ≤ _
    rw [← variance_eq_integral (X := id) aemeasurable_id, sumLaw_variance,
      Real.sq_sqrt hcard.le]

end SubsetCube
end

section
open Set MeasureTheory ProbabilityTheory OMA.S_mo_512617

namespace SubsetCube

theorem sumLaw_congr {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    sumLaw ι = sumLaw κ := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e
  have hm : MeasurePreserving E (cubeLaw ι) (cubeLaw κ) :=
    measurePreserving_piCongrLeft (fun _ => unitLaw) e
  unfold sumLaw
  rw [← hm.map_eq, Measure.map_map measurable_coordSum hm.measurable]
  congr 1
  ext x
  change (∑ i, x i) = ∑ j, E x j
  rw [← e.sum_comp (E x)]
  exact Finset.sum_congr rfl fun i _ =>
    (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : κ => ℝ) e x i).symm

theorem lift_coordSum {k : ℕ} (s : Finset (Fin k)) (x : Sample k) :
    liftBlock s coordSum x = subsetSum x s := by
  unfold liftBlock coordSum subsetSum
  rw [← Finset.attach_eq_univ, Finset.sum_attach _ x]

/-- The lower bound for the mean number of close, oriented pairs of disjoint j-sets. -/
theorem proven_H1 : SubsetAggregate.H1 := by
  classical
  apply SubsetAggregate.H1_of_pair
  intro k j hj hk s hs t ht hst
  have hsc : s.card = j := (Finset.mem_powersetCard.mp hs).2
  have htc : t.card = j := (Finset.mem_powersetCard.mp ht).2
  have hcard : Fintype.card s = j := (Fintype.card_coe s).trans hsc
  have : Nonempty s := (Finset.card_pos.mp (by omega : 0 < s.card)).coe_sort
  have heq := sumLaw_congr (s.equivOfCardEq (hsc.trans htc.symm))
  let G := fun x : Sample k => (liftBlock s coordSum x, liftBlock t coordSum x)
  have hG : MeasurePreserving G (cubeLaw (Fin k)) ((sumLaw s).prod (sumLaw s)) := by
    refine ⟨(measurable_liftBlock s measurable_coordSum).prodMk
      (measurable_liftBlock t measurable_coordSum), ?_⟩
    change (cubeLaw _).map (fun x => (liftBlock s coordSum x, liftBlock t coordSum x)) = _
    rw [pair_blocks s t hst measurable_coordSum measurable_coordSum]
    exact congrArg ((sumLaw s).prod ·) heq.symm
  let h := SubsetAggregate.width k j
  let A := {p : ℝ × ℝ | p.1 < p.2 ∧ p.2-p.1 ≤ h}
  have hA : MeasurableSet A := (measurableSet_lt measurable_fst measurable_snd).inter
    (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const)
  have hGinv : G ⁻¹' A = SubsetAggregate.pairEvent (s,t) h := by
    ext x
    simp [G, A, SubsetAggregate.pairEvent, lift_coordSum]
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hc : 1 ≤ (k.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j ≤ k)
  have hp : 0 < h := by dsimp [h, SubsetAggregate.width]; positivity
  have hsmall : h ≤ Real.sqrt (Fintype.card s) / 32 := by
    rw [hcard]
    apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have hb := sumLaw_oriented_close (ι := s) h hp hsmall
  rw [hcard] at hb
  change _ ≤ (volume.restrict (Icc (0 : Sample k) 1)).real (SubsetAggregate.pairEvent (s,t) h)
  rw [cube_eq, ← hGinv, hG.measureReal_preimage hA.nullMeasurableSet]
  exact hb

end SubsetCube
end

section
open Set MeasureTheory OMA.S_mo_512617 SubsetAggregate
open scoped ENNReal

namespace SubsetCube

private theorem signed_bound {ι : Type*} (s : Finset ι) [Nonempty s]
    (P : ι → Prop) [DecidablePred P] :
    (cubeLaw s).map (signedValue s P) ≤ ENNReal.ofReal (Real.sqrt (8/(s.card:ℝ))) • volume := by
  rw [← cube_eq, ← Fintype.card_coe]
  exact SubsetDensity.signed_sum_map_le_pred (fun i : s => P i)

private theorem sum_lift {k : ℕ} (s : Finset (Fin k)) (x : Sample k) :
    liftBlock s (fun y => ∑ i, y i) x = subsetSum x s := by
  exact Finset.sum_attach s x

private theorem gap_identities {k : ℕ} (s t u : Finset (Fin k)) (hd : Disjoint s t)
    (x : Sample k) :
    let A := subsetSum x (t ∩ u) - subsetSum x (s \ u)
    let B := subsetSum x (t \ u) - subsetSum x (s ∩ u)
    let C := subsetSum x (u \ (s ∪ t))
    A + C = subsetSum x u - subsetSum x s ∧
      B - C = subsetSum x t - subsetSum x u ∧ A + B = subsetSum x t - subsetSum x s := by
  dsimp only
  unfold subsetSum
  have hd' : Disjoint (s ∩ u) (t ∩ u) :=
    hd.mono Finset.inter_subset_left Finset.inter_subset_left
  have he : u ∩ (s ∪ t) = (s ∩ u) ∪ (t ∩ u) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  have hu := u.sum_inter_add_sum_sdiff (s ∪ t) x
  rw [he, Finset.sum_union hd'] at hu
  have hs := s.sum_inter_add_sum_sdiff u x
  have ht := t.sum_inter_add_sum_sdiff u x
  exact ⟨by linarith, by linarith, by linarith⟩

theorem obstruction_bound {k : ℕ} (s t u : Finset (Fin k)) (hd : Disjoint s t)
    (h : ℝ) (hh : 0 ≤ h)
    (ha : ((t ∩ u) ∪ (s \ u)).Nonempty) (hb : ((t \ u) ∪ (s ∩ u)).Nonempty) :
    (law k).real (tripleEvent (s,t) u h) ≤
      Real.sqrt (8/(((t ∩ u) ∪ (s \ u)).card:ℝ)) *
      Real.sqrt (8/(((t \ u) ∪ (s ∩ u)).card:ℝ)) * (h^2/2) := by
  classical
  let a := (t ∩ u) ∪ (s \ u)
  let b := (t \ u) ∪ (s ∩ u)
  let c := u \ (s ∪ t)
  have hab : Disjoint a b := by
    rw [Finset.disjoint_left] at hd ⊢
    simp only [a, b, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    grind
  have hc : Disjoint c (a ∪ b) := by
    rw [Finset.disjoint_left]
    simp only [a, b, c, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hda : Disjoint (t ∩ u) (s \ u) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdb : Disjoint (t \ u) (s ∩ u) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  let A := signedValue a (· ∈ t ∩ u)
  let B := signedValue b (· ∈ t \ u)
  let C := fun y : c → ℝ => ∑ i, y i
  have mA : Measurable A := signedValue_meas _ _
  have mB : Measurable B := signedValue_meas _ _
  have mC : Measurable C := by unfold C; fun_prop
  let μA := (cubeLaw a).map A
  let μB := (cubeLaw b).map B
  let μC := (cubeLaw c).map C
  let : IsProbabilityMeasure μA := Measure.isProbabilityMeasure_map mA.aemeasurable
  let : IsProbabilityMeasure μB := Measure.isProbabilityMeasure_map mB.aemeasurable
  let : IsProbabilityMeasure μC := Measure.isProbabilityMeasure_map mC.aemeasurable
  let : Nonempty a := ha.to_subtype
  let : Nonempty b := hb.to_subtype
  have boundA : μA ≤ ENNReal.ofReal (Real.sqrt (8/(a.card:ℝ))) • volume := by
    exact signed_bound a (· ∈ t ∩ u)
  have boundB : μB ≤ ENNReal.ofReal (Real.sqrt (8/(b.card:ℝ))) • volume := by
    exact signed_bound b (· ∈ t \ u)
  have hevent : tripleEvent (s,t) u h =
      {x | 0 < liftBlock a A x + liftBlock c C x ∧ 0 < liftBlock b B x - liftBlock c C x ∧
        liftBlock a A x + liftBlock b B x ≤ h} := by
    ext x
    have av := signed_on_union (t ∩ u) (s \ u) hda x
    have bv := signed_on_union (t \ u) (s ∩ u) hdb x
    have cv := sum_lift c x
    change liftBlock a A x = _ at av
    change liftBlock b B x = _ at bv
    change liftBlock c C x = _ at cv
    obtain ⟨e₁,e₂,e₃⟩ := gap_identities s t u hd x
    change (subsetSum x s < subsetSum x u ∧ subsetSum x u < subsetSum x t ∧
      subsetSum x t - subsetSum x s ≤ h) ↔ _
    simp only [Set.mem_ofPred_eq, av, bv, cv]
    change _ ↔ 0 < (subsetSum x (t ∩ u) - subsetSum x (s \ u)) + subsetSum x c ∧
      0 < (subsetSum x (t \ u) - subsetSum x (s ∩ u)) - subsetSum x c ∧
      (subsetSum x (t ∩ u) - subsetSum x (s \ u)) + (subsetSum x (t \ u) - subsetSum x (s ∩ u)) ≤ h
    rw [e₁,e₂,e₃, sub_pos, sub_pos]
  have main := SubsetTriangle.pullback_bound (cubeLaw (Fin k)) _ _ _
    (measurable_liftBlock a mA) (measurable_liftBlock b mB) (measurable_liftBlock c mC)
    μA μB μC (triple_blocks c a b hc hab mC mA mB).le boundA boundB h hh
  rw [← hevent] at main
  change (volume.restrict (Icc (0:Sample k) 1)).real _ ≤ _
  rw [cube_eq, Measure.real]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (show 0 ≤ h^2/2 by positivity)] using ENNReal.toReal_mono (by finiteness) main

theorem proven_H2 : SubsetAggregate.H2 := by
  apply H2_of_triple
  intro k j _ _ s hs t ht hd u hu hus hut
  obtain ⟨ha,hb,hc⟩ := SubsetDensity.block_constants s t u
    (Finset.mem_powersetCard.mp hs).2 (Finset.mem_powersetCard.mp ht).2
    (Finset.mem_powersetCard.mp hu).2 hus hut (width k j)
  rw [← hc]
  apply obstruction_bound s t u hd _ _ ha hb
  unfold width
  positivity

end SubsetCube
end

section
/-!
Credit: @ECqwq. Note 919861 gives the paper estimates. H1 lower-bounds
oriented disjoint pairs in a small window. H2 bounds the subset of
these with a third sum strictly in between. Their difference counts
only genuine neighbors, even on configurations with tied sums.
-/

open MeasureTheory OMA.S_mo_512617

namespace OMA.R_mo_512617_R1

def H1 : Prop := by
  classical
  exact ∀ k j : ℕ, 1 ≤ j → 2*j ≤ k →
    let sets := (Finset.univ : Finset (Fin k)).powersetCard j
    let near := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
      Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧
        subsetSum x p.2 - subsetSum x p.1 ≤ Real.sqrt j / (32 * k.choose j)
    let count := fun (e : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop) (x : Sample k) =>
      ∑ p ∈ sets.product sets, if e p x then (1:ℝ) else 0
    5 * ((k-j).choose j : ℝ) / 384 ≤ ∫ x in Set.Icc (0 : Sample k) 1, count near x

def H2 : Prop := by
  classical
  exact ∀ k j : ℕ, 1 ≤ j → 2*j ≤ k →
    let sets := (Finset.univ : Finset (Fin k)).powersetCard j
    let near := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
      Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧
        subsetSum x p.2 - subsetSum x p.1 ≤ Real.sqrt j / (32 * k.choose j)
    let between := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
      ∃ u ∈ sets, subsetSum x p.1 < subsetSum x u ∧ subsetSum x u < subsetSum x p.2
    let count := fun (e : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop) (x : Sample k) =>
      ∑ p ∈ sets.product sets, if e p x then (1:ℝ) else 0
    (∫ x in Set.Icc (0 : Sample k) 1, count (fun p y => near p y ∧ between p y) x)
      ≤ ((k-j).choose j : ℝ) / 128

lemma sum_meas {k : ℕ} (s : Finset (Fin k)) : Measurable (fun x : Sample k => subsetSum x s) := by
  unfold subsetSum
  fun_prop

lemma event_integrable {k : ℕ} {ι : Type} (pairs : Finset ι) (event : ι → Sample k → Prop)
    [∀ p x, Decidable (event p x)] (hm : ∀ p, MeasurableSet {x | event p x}) :
    IntegrableOn (fun x => ∑ p ∈ pairs, if event p x then (1:ℝ) else 0) (Set.Icc (0 : Sample k) 1) := by
  apply integrable_finsetSum
  intro p _
  have hc : IntegrableOn (fun _ : Sample k => (1 : ℝ)) (Set.Icc 0 1) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  apply (hc.indicator (hm p)).congr
  filter_upwards with x
  by_cases h : event p x <;> simp [Set.indicator, h]

lemma uniform_bound (h1 : H1) (h2 : H2) (k j : ℕ) (hj : 1 ≤ j) (hjk : 2*j ≤ k) :
    (1/192:ℝ) * (k-j).choose j ≤ expectedCount k j := by
  classical
  let sets := (Finset.univ : Finset (Fin k)).powersetCard j
  let near := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
    Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧
      subsetSum x p.2 - subsetSum x p.1 ≤ Real.sqrt j / (32 * k.choose j)
  let between := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
    ∃ u ∈ sets, subsetSum x p.1 < subsetSum x u ∧ subsetSum x u < subsetSum x p.2
  let adj := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
    Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧ ¬ between p x
  let bad := fun p x => near p x ∧ between p x
  let count := fun (e : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop) (x : Sample k) =>
    ∑ p ∈ sets.product sets, if e p x then (1:ℝ) else 0
  have mb : ∀ p, MeasurableSet {x | between p x} := by
    intro p
    simp only [between, Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro u
    by_cases hu : u ∈ sets
    · simp only [hu, true_and]
      exact (measurableSet_lt (sum_meas p.1) (sum_meas u)).inter
        (measurableSet_lt (sum_meas u) (sum_meas p.2))
    · simp [hu]
  have mn : ∀ p, MeasurableSet {x | near p x} := by
    intro p
    by_cases h : Disjoint p.1 p.2
    · simp only [near, h, true_and]
      exact (measurableSet_lt (sum_meas p.1) (sum_meas p.2)).inter
        (measurableSet_le ((sum_meas p.2).sub (sum_meas p.1)) (measurable_const (a := Real.sqrt j / (32 * k.choose j))))
    · simp [near, h]
  have ma : ∀ p, MeasurableSet {x | adj p x} := by
    intro p
    by_cases h : Disjoint p.1 p.2
    · simp only [adj, h, true_and]
      exact (measurableSet_lt (sum_meas p.1) (sum_meas p.2)).inter (mb p).compl
    · simp [adj, h]
  have integ (e : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop)
      (hm : ∀ p, MeasurableSet {x | e p x}) : IntegrableOn (count e) (Set.Icc (0 : Sample k) 1) :=
    @event_integrable k _ (sets.product sets) e (fun p x => Classical.propDecidable (e p x)) hm
  have ha := integ adj ma
  have hb := integ bad (fun p => (mn p).inter (mb p))
  have hc := integ near mn
  have he (x : Sample k) : count adj x = (adjacentDisjointCount k j x : ℝ) := by
    simp only [count, Finset.sum_boole, adjacentDisjointCount, adj, between, sets]
  have hmono : (∫ x in Set.Icc (0 : Sample k) 1, count near x) ≤
      (∫ x in Set.Icc (0 : Sample k) 1, count adj x) + ∫ x in Set.Icc (0 : Sample k) 1, count bad x := by
    rw [← integral_add ha hb]
    apply integral_mono hc (ha.add hb)
    intro x
    change count near x ≤ count adj x + count bad x
    simp only [count, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    by_cases h : near p x
    · by_cases hi : between p x <;> simp [adj, bad, h, hi, h.1, h.2.1]
    · by_cases hadj : adj p x <;> simp [bad, h, hadj]
  have first : 5 * ((k-j).choose j : ℝ) / 384 ≤ ∫ x in Set.Icc (0 : Sample k) 1, count near x := by
    exact h1 k j hj hjk
  have second : (∫ x in Set.Icc (0 : Sample k) 1, count bad x) ≤ ((k-j).choose j : ℝ) / 128 := by
    exact h2 k j hj hjk
  simp only [he] at hmono
  unfold expectedCount
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_512617.main := by
  intro h1 h2
  refine ⟨1/192, 1/100, by norm_num, by norm_num, 8, ?_⟩
  intro k hk beta hbeta
  dsimp only
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  rw [abs_lt] at hbeta
  unfold betaStar at hbeta
  have hlo : 1/8 ≤ beta := by nlinarith [hbeta.1]
  have hhi : beta ≤ 1/2 := by nlinarith [hbeta.2]
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 ≤ beta * k := mul_nonneg (by linarith) (by positivity)
  have hfloor := Nat.floor_le hpos
  have hj : 1 ≤ ⌊beta * (k:ℝ)⌋₊ := (Nat.one_le_floor_iff _).2 (by
    nlinarith [mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg k)])
  have h2j : 2 * ⌊beta * (k:ℝ)⌋₊ ≤ k := by
    exact_mod_cast (show (2:ℝ) * ⌊beta * (k:ℝ)⌋₊ ≤ k by
      linarith [mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg k)])
  exact uniform_bound h1 h2 k _ hj h2j

end OMA.R_mo_512617_R1
end

theorem OMA.solution : type_of% @OMA.S_mo_512617.main :=
  OMA.R_mo_512617_R1.main SubsetCube.proven_H1 SubsetCube.proven_H2
