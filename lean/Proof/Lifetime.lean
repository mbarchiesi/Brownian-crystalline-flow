module

public import Proof.Times
public import Mathlib.MeasureTheory.Integral.Layercake
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Gaussian.Symmetry
public import Mathlib.Probability.Distributions.Gamma

@[expose] public section

/- BcfLifetime.Margin -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

def innerSize (σ V : Field N) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ (_ : ∃ x, ∀ y, σ (y-x) ≤ r → V y < 0), ENNReal.ofReal r

open Classical in
def survivalMargin (σ V : Field N) : ℝ≥0∞ :=
  if ∃ x, V x < 0 then innerSize σ V else ∞

theorem measurableMargin {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {σ : Field N} (hσ : NormData σ)
    (V : Z → Field N) (hv : Continuous (fun p : Z × X N => V p.1 p.2)) :
    Measurable (fun z => survivalMargin σ (V z)) := by
  classical
  have ha : IsOpen {z | ∃ x, V z x < 0} := by
    rw [ofPred_exists]
    exact isOpen_iUnion fun x => isOpen_lt
      (hv.comp (continuous_id.prodMk (continuous_const (y := x)))) continuous_const
  have hop (x : X N) (r : ℝ) : IsOpen {z | ∀ y, σ (y-x) ≤ r → V z y < 0} := by
    let K := {y : X N | σ (y-x) ≤ r}
    have hK : IsCompact K := by
      simpa only [hσ.bipolar_eq] using hσ.polar_norm.compactWulff x r
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let A : Set (Z × K) := {p | 0 ≤ V p.1 p.2}
    have hA : IsClosed A :=
      isClosed_le continuous_const (hv.comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
    have eq : {z | ∀ y, σ (y-x) ≤ r → V z y < 0} = (Prod.fst '' A)ᶜ := by
      ext z
      constructor
      · rintro h ⟨⟨u,y⟩,hp,rfl⟩
        exact (h y y.property).not_ge hp
      · intro h y hy
        exact lt_of_not_ge (fun hh => h ⟨(z,⟨y,hy⟩),hh,rfl⟩)
    rw [eq]
    exact (isClosedMap_fst_of_compactSpace _ hA).isOpen_compl
  refine Measurable.ite ha.measurableSet ?_ measurable_const
  apply measurable_of_Ioi
  intro u
  have eq : (fun z => innerSize σ (V z)) ⁻¹' Ioi u =
      ⋃ r : ℝ, ⋃ (_ : u < ENNReal.ofReal r), ⋃ x : X N,
        {z | ∀ y, σ (y-x) ≤ r → V z y < 0} := by
    ext z
    simp only [mem_preimage, mem_Ioi, innerSize, lt_iSup_iff, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨r,⟨x,hx⟩,hr⟩
      exact ⟨r,hr,x,hx⟩
    · rintro ⟨r,hr,x,hx⟩
      exact ⟨r,⟨x,hx⟩,hr⟩
  rw [eq]
  exact (isOpen_iUnion fun r => isOpen_iUnion fun _ =>
    isOpen_iUnion fun x => hop x r).measurableSet

/-- On each fixed Gaussian fibre, two living phases of inradius at most r
cannot have parameters farther apart than r / k. -/
theorem marginBound {σ : Field N} {k : ℝ} {V : ℝ → Field N} (hσ : NormData σ) (hk : 0 < k)
    (ho : OrderedAt σ k V) (r : ℝ) (hr : 0 ≤ r) :
    gaussianReal 0 1 {a | survivalMargin σ (V a) ≤ ENNReal.ofReal r} ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ / k) * ENNReal.ofReal r := by
  classical
  let D := {a | survivalMargin σ (V a) ≤ ENNReal.ofReal r}
  rcases D.eq_empty_or_nonempty with hD|hD
  · change gaussianReal 0 1 D ≤ _
    rw [hD, measure_empty]
    exact bot_le
  have alive (a : ℝ) (ha : a ∈ D) : ∃ x, V a x < 0 := by
    by_contra hn
    change survivalMargin σ (V a) ≤ _ at ha
    rw [survivalMargin, ite_eq_right hn] at ha
    exact ENNReal.ofReal_lt_top.not_ge ha
  have gap (a : ℝ) (ha : a ∈ D) (b : ℝ) (hb : b ∈ D) : a - b ≤ r / k := by
    rw [le_div_iff₀ hk, mul_comm]
    by_contra! h
    obtain ⟨u,hu,hu'⟩ := exists_between h
    have hab : b < a := sub_pos.mp (pos_of_mul_pos_right (hr.trans_lt h) hk.le)
    obtain ⟨x,hx⟩ := alive a ha
    have hall : ∃ x, ∀ y, σ (y-x) ≤ u → V b y < 0 := by
      refine ⟨x, fun y hy => ?_⟩
      have he : σ (x-y) = σ (y-x) := by
        simpa only [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] using hσ.2.2.1 (-1) (y-x)
      exact (ho a b hab x y (he.trans_lt (hy.trans_lt hu'))).trans_lt hx
    change survivalMargin σ (V b) ≤ _ at hb
    rw [survivalMargin, ite_eq_left (alive b hb)] at hb
    have hh : ENNReal.ofReal u ≤ innerSize σ (V b) :=
      le_iSup_of_le u (le_iSup_of_le hall le_rfl)
    exact ((ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt hu)).mpr hu).not_ge (hh.trans hb)
  obtain ⟨b,hb⟩ := hD
  have hne : D.Nonempty := ⟨b,hb⟩
  have hbd : BddBelow D := ⟨b - r/k, fun x hx => sub_le_comm.mp (gap b hb x hx)⟩
  have hsub : D ⊆ Icc (sInf D) (sInf D + r / k) := by
    intro x hx
    refine ⟨csInf_le hbd hx, sub_le_iff_le_add.mp (le_csInf hne fun y hy => ?_)⟩
    exact sub_le_comm.mp (gap x hx y hy)
  have hl := le_add_of_nonneg_right (a := sInf D) (div_nonneg hr hk.le)
  let ν := gaussianReal 0 1
  have hp := Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 (v := 1) one_ne_zero hl
    Ioo_subset_Icc_self Set.Subset.rfl
  simp only [NNReal.coe_one, Real.sqrt_one, div_one, sub_zero] at hp
  have hd := (Probability.lipschitzWith_cdf_gaussianReal 0 (v := 1) one_ne_zero).dist_le_mul
    (sInf D + r/k) (sInf D)
  rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (div_nonneg hr hk.le),
    NNReal.coe_one, mul_one, Real.coe_toNNReal _ (by positivity)] at hd
  have hreal : ν.real D ≤ (Real.sqrt (2 * Real.pi))⁻¹ / k * r := by
    refine (measureReal_mono hsub).trans ?_
    unfold ν
    rw [hp]
    exact ((le_abs_self _).trans hd).trans_eq (by ring)
  rw [← ENNReal.ofReal_mul (by positivity)]
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)] using
    ENNReal.ofReal_le_ofReal hreal

end BCF
end
end

/- BcfLifetime.Probability -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

theorem marginProbability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Ω → PathSpace} (hw : HasLaw W wienerMeasure μ)
    {σ : Field N} (hσ : NormData σ) {V : PathSpace → ℝ → Field N}
    {k : ℝ} (hf : PhaseFamily σ k V)
    {Z : PathSpace → PathSpace} {A : PathSpace → ℝ} (hz : Measurable Z) (ha : Measurable A)
    (hlaw : HasLaw (fun w => (Z w, A w))
      ((wienerMeasure.map Z).prod (gaussianReal 0 1)) wienerMeasure)
    {Y : Ω → Field N}
    (hy : ∀ᵐ ω ∂μ, ∀ x, Y ω x = V (Z (W ω)) (A (W ω)) x)
    (r : ℝ) (hr : 0 ≤ r) :
    μ {ω | survivalMargin σ (Y ω) ≤ ENNReal.ofReal r} ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ / k) * ENNReal.ofReal r := by
  let ν := wienerMeasure.map Z
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr inferInstance
  let B := {p : PathSpace × ℝ | survivalMargin σ (V p.1 p.2) ≤ ENNReal.ofReal r}
  have hc : Continuous (fun p : (PathSpace × ℝ) × X N => V p.1.1 p.1.2 p.2) :=
    hf.2.1.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hB : MeasurableSet B := measurableSet_le
    (measurableMargin hσ (fun p : PathSpace × ℝ => V p.1 p.2) hc) measurable_const
  have hmeas : MeasurableSet {w | (Z w,A w) ∈ B} := by
    exact hB.preimage (hz.prodMk ha)
  calc
    _ = μ {ω | (Z (W ω), A (W ω)) ∈ B} := by
      apply measure_congr
      filter_upwards [hy] with ω hω
      rw [funext hω]
      rfl
    _ = wienerMeasure {w | (Z w,A w) ∈ B} := hw.measure_eq hmeas
    _ = (ν.prod (gaussianReal 0 1)) B := hlaw.measure_eq hB
    _ ≤ _ := by
      rw [Measure.prod_apply hB]
      refine le_trans (lintegral_mono (g := fun _ =>
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ / k) * ENNReal.ofReal r)
        (fun z => marginBound hσ hf.1 (hf.2.2.1 z) r hr)) ?_
      rw [lintegral_const, measure_univ, mul_one]

end BCF
end
end

/- BcfLifetime.Radius -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF

variable {N : ℕ}

private def pathPeak (δ : ℝ≥0) (w : PathSpace) : ℝ := sSup (w '' Iic δ)

private lemma compactTimes (δ : ℝ≥0) : IsCompact (Iic δ) :=
  Icc_bot (a := δ) ▸ isCompact_Icc

private lemma pathPeak_law (δ : ℝ≥0) :
    HasLaw (pathPeak δ) ((gaussianReal 0 δ).map (|·|)) wienerMeasure := by
  have heq : pathPeak δ = (fun w : PathSpace => ⨆ t : Iic δ, w t) := by
    funext w
    rw [pathPeak, Set.image_eq_range]
    rfl
  rw [heq]
  exact isBrownianReal_eval_wienerMeasure.hasLaw_iSup_Iic_map_abs δ

private lemma pathPeak_moment (δ : ℝ≥0) :
    MemLp (pathPeak δ) 2 wienerMeasure ∧
      (∫ w, pathPeak δ w ^ 2 ∂wienerMeasure) = (δ : ℝ) := by
  have h := pathPeak_law δ
  have hs : StronglyMeasurable (fun x : ℝ => x ^ 2) := by fun_prop
  refine ⟨h.memLp ?_, ?_⟩
  · apply (memLp_map_measure_iff aestronglyMeasurable_id
      continuous_abs.measurable.aemeasurable).mpr
    exact (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).abs
  · refine (h.integral_comp hs.aestronglyMeasurable).trans ?_
    rw [integral_map continuous_abs.measurable.aemeasurable hs.aestronglyMeasurable]
    simp only [sq_abs, Probability.integral_sq_gaussianReal, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]

private lemma max_sq_bound (x y : ℝ) : max x y ^ 2 ≤ x ^ 2 + y ^ 2 := by
  rcases max_choice x y with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

/-- Reflection controls the two one-sided maxima separately. -/
private lemma absolutePeak (δ : ℝ≥0) :
    ∃ Z : PathSpace → ℝ, Measurable Z ∧ MemLp Z 2 wienerMeasure ∧
      (∀ w : PathSpace, ∀ u ≤ δ, |w u| ≤ Z w) ∧
      (∫ w, Z w ^ 2 ∂wienerMeasure) ≤ 4 * (δ : ℝ) := by
  have hm : Continuous (pathPeak δ) :=
    (compactTimes δ).continuous_sSup (f := fun w : PathSpace => ⇑w) continuous_eval
  have hn : HasLaw (fun w : PathSpace => -w) wienerMeasure wienerMeasure :=
    ⟨measurable_neg.aemeasurable, map_neg_wienerMeasure⟩
  obtain ⟨hp, hi⟩ := pathPeak_moment δ
  let Z := fun w => max (pathPeak δ w) (pathPeak δ (-w))
  have hz : MemLp Z 2 wienerMeasure := hp.sup (hn.memLp_comp hp)
  refine ⟨Z, hm.measurable.max (hm.measurable.comp measurable_neg), hz, ?_, ?_⟩
  · intro w u hu
    have hu' (v : PathSpace) : v u ≤ pathPeak δ v :=
      le_csSup ((compactTimes δ).image v.continuous).bddAbove
        (Set.mem_image_of_mem v (mem_Iic.mpr hu))
    exact abs_le'.mpr ⟨(hu' w).trans (le_max_left _ _), (hu' (-w)).trans (le_max_right _ _)⟩
  · have hn' : Integrable (fun w => pathPeak δ (-w) ^ 2) wienerMeasure :=
      (hn.memLp_comp hp).integrable_sq
    have hi' : (∫ w, pathPeak δ (-w) ^ 2 ∂wienerMeasure) = (δ : ℝ) :=
      (hn.integral_comp hp.integrable_sq.aestronglyMeasurable).trans hi
    calc
      _ ≤ ∫ w, pathPeak δ w ^ 2 + pathPeak δ (-w) ^ 2 ∂wienerMeasure :=
        integral_mono hz.integrable_sq (hp.integrable_sq.add hn') fun _ => max_sq_bound _ _
      _ = (δ : ℝ) + δ := by rw [integral_add hp.integrable_sq hn', hi, hi']
      _ ≤ _ := by linarith [δ.coe_nonneg]

/-- The nonnegative variance gives Cauchy–Schwarz against the constant one. -/
private lemma meanMax_le {Z : PathSpace → ℝ} (hz : MemLp Z 2 wienerMeasure)
    {d : ℝ} (hi : (∫ w, Z w ^ 2 ∂wienerMeasure) ≤ d) (A B : ℝ) :
    (∫ w, max A (B * Z w) ∂wienerMeasure) ≤ Real.sqrt (A ^ 2 + B ^ 2 * d) := by
  let T := fun w => max A (B * Z w)
  have ht : MemLp T 2 wienerMeasure := (memLp_const A).sup (hz.const_mul B)
  have hv := variance_nonneg T wienerMeasure
  rw [variance_eq_sub ht, sub_nonneg] at hv
  apply Real.le_sqrt_of_sq_le
  refine hv.trans ?_
  calc
    _ ≤ ∫ w, A ^ 2 + B ^ 2 * Z w ^ 2 ∂wienerMeasure := by
      refine integral_mono ht.integrable_sq
        ((integrable_const _).add (hz.integrable_sq.const_mul _)) ?_
      intro w
      change max A (B * Z w) ^ 2 ≤ A ^ 2 + B ^ 2 * Z w ^ 2
      rw [← mul_pow]
      exact max_sq_bound _ _
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (hz.integrable_sq.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (sq_nonneg _))

theorem sharpRadius {c G β : ℝ} (hN : 2 ≤ N) (hc : 0 < c) (hG : 0 ≤ G) (hβ : 0 < β)
    {δ : ℝ≥0} (hd : 0 < δ) :
    ∃ R : PathSpace → ℝ, Measurable R ∧ (∀ w, 0 < R w) ∧
      (∀ w, (δ : ℝ) ≤ c * R w ^ 2 / (64 * (N : ℝ))) ∧
      (∀ (s : ℝ≥0) (w : PathSpace), ∀ v ∈ Icc s (s + δ),
        G * (δ : ℝ) + |(β • w) v - (β • w) s| ≤ c * R (futurePath s w) / 4) ∧
      (∫⁻ w, ENNReal.ofReal (R w) ∂wienerMeasure) ≤
        ENNReal.ofReal (8 * Real.sqrt ((δ : ℝ) * ((N : ℝ) / c + β^2 / c^2)) +
          4 * G * (δ : ℝ) / c) := by
  obtain ⟨Z, hm, hz, hub, hi⟩ := absolutePeak δ
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd' : 0 < (δ : ℝ) := hd
  let A := 8 * Real.sqrt ((N : ℝ) * δ / c)
  let B := 4 * β / c
  let D := 4 * G * (δ : ℝ) / c
  let R := fun w => max A (B * Z w + D)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hR (w : PathSpace) : 0 < R w := hA.trans_le (le_max_left _ _)
  refine ⟨R, measurable_const.max ((hm.const_mul _).add measurable_const), hR, ?_, ?_, ?_⟩
  · intro w
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = c * A ^ 2 := by
        unfold A
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le (le_max_left _ _) 2) hc.le
  · intro s w v hv
    have hsub : v - s ≤ δ := tsub_le_iff_right.mpr ((add_comm s δ) ▸ hv.2)
    have hinc := hub (futurePath s w) (v - s) hsub
    change |w (s + (v - s)) - w s| ≤ _ at hinc
    rw [add_tsub_cancel_of_le hv.1] at hinc
    change G * _ + |β * w v - β * w s| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos hβ]
    calc
      _ = c * (B * |w v - w s| + D) / 4 := by unfold B D; field_simp; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ hc.le
        exact (add_le_add (mul_le_mul_of_nonneg_left hinc hB.le) le_rfl).trans
          (le_max_right _ _)
  · let T := fun w => max A (B * Z w)
    have hT : MemLp T 2 wienerMeasure := (memLp_const A).sup (hz.const_mul B)
    have hr : MemLp R 2 wienerMeasure :=
      (memLp_const A).sup ((hz.const_mul B).add (memLp_const D))
    have ht := hT.integrable (by norm_num)
    have hri := hr.integrable (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal hri (ae_of_all _ fun w => (hR w).le)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∫ w, T w + D ∂wienerMeasure := by
        refine integral_mono hri (ht.add (integrable_const D)) ?_
        intro w
        exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_right hD))
          (add_le_add (le_max_right _ _) le_rfl)
      _ ≤ Real.sqrt (A ^ 2 + B ^ 2 * (4 * (δ : ℝ))) + D := by
        rw [integral_add ht (integrable_const D), integral_const, probReal_univ, one_smul]
        exact add_le_add (meanMax_le hz hi A B) le_rfl
      _ = _ := by
        have he : A ^ 2 + B ^ 2 * (4 * (δ : ℝ)) =
            (8 : ℝ) ^ 2 * ((δ : ℝ) * ((N : ℝ) / c + β ^ 2 / c ^ 2)) := by
          unfold A B
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
        rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]

theorem wienerExceeds (a : ℝ) : ∀ᵐ w ∂wienerMeasure, ∃ t : ℝ≥0, a < w t := by
  have ht : Tendsto (fun n : ℕ => |a| / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hc := (Probability.lipschitzWith_cdf_gaussianReal 0 (v := 1) one_ne_zero).continuous
  have hlim : Tendsto (fun n : ℕ =>
      2 * cdf (gaussianReal 0 1) (|a| / Real.sqrt ((n : ℝ) + 1)) - 1) atTop (𝓝 0) := by
    have hl := ((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((hc.tendsto 0).comp ht)).sub (tendsto_const_nhds (x := (1 : ℝ)))
    norm_num [Probability.cdf_gaussianReal_self 0 (v := 1) one_ne_zero] at hl
    exact hl
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) measureReal_nonneg
  let t := (n : ℝ≥0) + 1
  have ht' : t ≠ 0 := Nat.cast_add_one_ne_zero n
  have : IsProbabilityMeasure ((gaussianReal 0 t).map (|·|)) :=
    (Measure.isProbabilityMeasure_map_iff continuous_abs.measurable.aemeasurable).mpr inferInstance
  refine (measureReal_mono (s₂ := {w | pathPeak t w ≤ |a|}) ?_).trans_eq ?_
  · intro w hw
    refine csSup_le (s := w '' Iic t) ⟨w t, t, mem_Iic.mpr le_rfl, rfl⟩ ?_
    rintro _ ⟨u, _, rfl⟩
    exact (le_of_not_gt fun hu => hw ⟨u, hu⟩).trans (le_abs_self a)
  · rw [(pathPeak_law t).measureReal_eq (p := (· ≤ |a|)) measurableSet_Iic]
    change ((gaussianReal 0 t).map (|·|)).real (Iic |a|) = _
    rw [← cdf_eq_real, Measure.cdf_map_abs_of_isNegInvariant _ (abs_nonneg a),
      Probability.cdf_gaussianReal_eq_cdf_zero_one 0 ht', sub_zero]
    simp [t]

end BCF
end
end

/- BcfLifetime.Persistence -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

theorem loseMargin {ρ σ : Field N} {g : Force N} {w : Signal} {U : Y N → ℝ}
    {c C G M R : ℝ} {s t : ℝ≥0}
    (hρ : NormData ρ) (hc : 0 < c) (hC : 0 < C)
    (hcomp : ∀ y, σ y ≤ C * ρ y) (hu : Continuous U) (hrange : RangeBound ρ g σ w c U)
    (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hb : ∀ᵐ u ∂(volume.restrict (Icc 0 (t : ℝ))), Bounds σ g G M u)
    (hR : 0 < R) (hst : s < t)
    (ha : ((t-s : ℝ≥0) : ℝ) ≤ c * R ^ 2 / (64 * (N : ℝ)))
    (hw : ∀ v ∈ Icc s (s + (t-s)), G * ((t-s : ℝ≥0) : ℝ) + |w v - w s| ≤ c * R / 4)
    (hs : ∃ x, U (x,s) < 0) (ht : ¬∃ x, U (x,t) < 0) :
    survivalMargin σ (fun y => U (y,s)) ≤ ENNReal.ofReal (C * R) := by
  classical
  rw [survivalMargin, ite_eq_left hs]
  apply iSup_le
  intro r
  apply iSup_le
  rintro ⟨x,hx⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra! h
  let K := {y : X N | ρ (y-x) ≤ R}
  have hk : IsCompact K := by
    simpa only [hρ.bipolar_eq] using hρ.polar_norm.compactWulff x R
  have he : ρ (x-x) = 0 := (hρ.2.1 _).mpr (sub_self x)
  have hn : K.Nonempty := ⟨x,he.trans_le hR.le⟩
  let V := fun y => U (y,s)
  have hv : Continuous V := hu.comp (continuous_id.prodMk continuous_const)
  obtain ⟨a,_,_,hl⟩ := hk.exists_sInf_image_eq_and_le hn hv.continuousOn
  obtain ⟨b,hb',_,hu'⟩ := hk.exists_sSup_image_eq_and_ge hn hv.continuousOn
  have hneg : V b < 0 := hx b (((hcomp _).trans
    (mul_le_mul_of_nonneg_left hb' hC.le)).trans h.le)
  have heq : s + (t - s) = t := add_tsub_cancel_of_le hst.le
  have ht0 : (0 : ℝ) < t := (NNReal.coe_pos.mpr ((show (0 : ℝ≥0) ≤ s from bot_le).trans_lt hst))
  have htime : (s : ℝ) + ((t - s : ℝ≥0) : ℝ) ≤ t := by
    rw [← NNReal.coe_add, heq]
  have hres := hrange hc t G M ht0 hG hM hb x R hR s (t-s) (tsub_pos_of_lt hst)
    htime ha hw (V a) (V b) (fun y hy => ⟨hl y hy,hu' y hy⟩)
    x (he.trans_le (by positivity)) t ⟨hst.le,heq.ge⟩
  exact ht ⟨x,hres.2.trans_lt hneg⟩

end BCF
end
end

/- BcfLifetime.Window -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

theorem forcedWindow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Ω → PathSpace}
    (hm : StronglyMeasurable W) (hw : HasLaw W wienerMeasure μ) (h0 : ∀ ω, W ω 0 = 0)
    {φ ψ : Field N} {g : Force N} {E : Set (X N)} {β c C : ℝ} {J : Solver N} {S : FlowMap N}
    (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ)
    (hg : LocalForce (polar ψ) g) (he : ProperPhase E) (hβ : 0 < β)
    (hc : 0 < c) (hC : 0 < C)
    (hcomp : ∀ x, c * polar φ x ≤ polar ψ x ∧ polar ψ x ≤ C * polar φ x)
    (hs : Continuous S)
    (hl : ∀ w : PathSpace, GoodPath w →
      HasLimit (polar ψ) J g (sd (polar ψ) E) w (S w))
    (hcrit : ∀ ω, ∀ t : ℝ≥0, (t : ℝ≥0∞) < lifetime (S (β • W ω)) ↔
      ∃ x, S (β • W ω) (x,t) < 0)
    {s t : ℝ≥0} (_hs0 : 0 < s) (hst : s < t)
    {G M : ℝ} (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hb : ∀ᵐ u ∂(volume.restrict (Icc 0 (t : ℝ))), Bounds (polar ψ) g G M u)
    {H : PathSpace} {Z : PathSpace → PathSpace} {A : PathSpace → ℝ}
    (hsp : GaussianSplit M s H A Z)
    (hf : PhaseFamily (polar ψ) (β * cWeight M s) (tiltedValue β s H S))
    (hr : ∀ᵐ w ∂wienerMeasure, ∀ x, S (β • w) (x,s) = tiltedValue β s H S (Z w) (A w) x) :
    μ.real (lifetimeWindow (fun ω => lifetime (S (β • W ω))) s t) ≤
      C / (β * cWeight M s * Real.sqrt (2 * Real.pi)) *
        (8 * Real.sqrt (((t : ℝ) - s) * ((N : ℝ) / c + β^2 / c^2)) +
          4 * G * ((t : ℝ) - s) / c) := by
  let k := β * cWeight M s
  have hk : 0 < k := hf.1
  let D := fun w : PathSpace => survivalMargin (polar ψ) (fun x => S (β • w) (x,s))
  have hσ := hψ.polar_norm
  have hd : Measurable D := by
    have hc' : Continuous (fun w : PathSpace => β • w) :=
      (show Continuous (fun _ : PathSpace => β) from continuous_const).smul continuous_id
    exact measurableMargin hσ _ (((hs.comp hc').comp continuous_fst).eval
      (continuous_snd.prodMk continuous_const))
  obtain ⟨_,hsd⟩ := sd_lip hσ he
  have hgood (w : PathSpace) (hz : w 0 = 0) : GoodPath (β • w : PathSpace) :=
    ⟨(β • w : PathSpace).continuous, by simp [hz]⟩
  have hfull (ω : Ω) := hl _ (hgood (W ω) (h0 ω))
  have hpast (ω : Ω) (x : X N) :
      S (β • pastPath s (W ω)) (x,s) = S (β • W ω) (x,s) := by
    have hz : pastPath s (W ω) 0 = 0 := by simp [pastPath, h0]
    apply HasLimit.causal hN hφ hσ hj h₂ hg hsd.continuous continuous_id monotone_id rfl
      (sd_lipschitz hσ hσ.continuous he) (hgood _ hz) (hgood _ (h0 ω))
      (hl _ (hgood _ hz)) (hfull ω) (x,s)
    intro u hu
    change β * W ω (min s u) = β * W ω u
    rw [min_eq_right hu]
  obtain ⟨_,_,_,ha,hz,_,_,hlaw,_⟩ := hsp
  let L := (Real.sqrt (2 * Real.pi))⁻¹ / k
  have hL : 0 < L := by unfold L; positivity
  have hbd (r : ℝ) (hr0 : 0 ≤ r) :
      μ {ω | D (pastPath s (W ω)) ≤ ENNReal.ofReal r} ≤ ENNReal.ofReal L * ENNReal.ofReal r := by
    refine marginProbability hw hσ hf hz ha hlaw ?_ r hr0
    filter_upwards [hw.ae hr] with ω hω x
    exact (hpast ω x).trans (hω x)
  obtain ⟨R,hmR,hR,htime,hinc,hint⟩ := sharpRadius hN hc hG hβ (tsub_pos_of_lt hst)
  let A := 8 * Real.sqrt (((t : ℝ) - s) * ((N : ℝ) / c + β^2 / c^2)) +
    4 * G * ((t : ℝ) - s) / c
  rw [NNReal.coe_sub hst.le] at hint
  have hcond := randomTube (R := fun w => C * R w) hm.measurable hw s hd hbd
    (measurable_const.mul hmR) (fun w => (mul_pos hC (hR w)).le)
  have hevent : μ (lifetimeWindow (fun ω => lifetime (S (β • W ω))) s t) ≤
      ENNReal.ofReal L * (ENNReal.ofReal C * ENNReal.ofReal A) := by
    refine le_trans (measure_mono ?_) (hcond.trans ?_)
    · rintro ω ⟨hw1,hw2⟩
      change survivalMargin (polar ψ) (fun y => S (β • pastPath s (W ω)) (y,s)) ≤ _
      simp_rw [hpast]
      have hrg := rangePersists hN hφ hσ hj h₂ hg hc (fun y => (hcomp y).1)
        hsd.continuous (hfull ω)
      exact loseMargin hφ.polar_norm hc hC (fun y => (hcomp y).2)
        (S (β • W ω)).continuous hrg hG hM hb (hR _) hst (htime _) (hinc s (W ω))
        ((hcrit ω s).mp hw1) (fun ht => hw2.not_gt ((hcrit ω t).mpr ht))
    · simp_rw [ENNReal.ofReal_mul hC.le]
      rw [lintegral_const_mul _ hmR.ennreal_ofReal]
      exact mul_le_mul_right (mul_le_mul_right hint _) _
  have hΔ : 0 < (t : ℝ) - s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  have hA : 0 ≤ A := by unfold A; positivity
  rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul hL.le] at hevent
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hevent
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  refine hreal.trans_eq ?_
  change (Real.sqrt (2 * Real.pi))⁻¹ / k * (C * A) =
    C / (k * Real.sqrt (2 * Real.pi)) * A
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

end BCF
end
end

/- BcfLifetime.Criterion -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

/-- A large enough ball controls any prescribed finite time interval. -/
private theorem nonnegativeAfter {ρ σ : Field N} {g : Force N} {w : Signal}
    {U : Y N → ℝ} {c : ℝ} (hN : 2 ≤ N) (hρ : NormData ρ) (hc : 0 < c)
    (hg : LocalForce σ g) (hw : Continuous w)
    (hu : Continuous U) (hr : RangeBound ρ g σ w c U)
    {s t : ℝ≥0} (hst : s < t) (hs : ∀ y, 0 ≤ U (y,s)) (x : X N) :
    0 ≤ U (x,t) := by
  let a := t - s
  have ha : 0 < a := tsub_pos_of_lt hst
  have hend : s + a = t := add_tsub_cancel_of_le hst.le
  have hT : 0 < (s : ℝ) + (a : ℝ) :=
    add_pos_of_nonneg_of_pos s.coe_nonneg (NNReal.coe_pos.mpr ha)
  obtain ⟨G, M, hG, hM, hb⟩ := hg.2 _ hT
  let F (v : ℝ≥0) := G * (a : ℝ) + |w v - w s|
  have hF : Continuous F := continuous_const.add (hw.sub continuous_const).abs
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := s) (b := s + a)).bddAbove_image hF.continuousOn
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨R, hR⟩ := exists_gt (max (Real.sqrt ((a : ℝ) * (64 * (N : ℝ)) / c)) (B * 4 / c))
  have hsq := Real.sqrt_le_iff.mp ((le_max_left _ _).trans hR.le)
  have hpos : 0 < R := (Real.sqrt_nonneg _).trans_lt ((le_max_left _ _).trans_lt hR)
  have hd : (a : ℝ) ≤ c * R ^ 2 / (64 * (N : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr ((div_le_iff₀' hc).mp hsq.2)
  have hosc : ∀ v ∈ Icc s (s + a), F v ≤ c * R / 4 := by
    intro v hv
    refine (hB (mem_image_of_mem F hv)).trans ?_
    exact (le_div_iff₀ (by norm_num)).mpr ((div_le_iff₀' hc).mp ((le_max_right _ _).trans hR.le))
  have hK : IsCompact {y | ρ (y - x) ≤ R} := by
    simpa only [hρ.bipolar_eq] using hρ.polar_norm.compactWulff x R
  have hV : Continuous fun y => U (y,s) := hu.comp (continuous_id.prodMk continuous_const)
  obtain ⟨L, hL⟩ := hK.bddAbove_image hV.continuousOn
  have hcenter : ρ (x - x) = 0 := (hρ.2.1 _).mpr (sub_self x)
  have ht : t ∈ Icc s (s + a) := ⟨hst.le, hend.ge⟩
  exact (hr hc _ G M hT hG hM hb x R hpos s a ha le_rfl hd hosc 0 L
    (fun y hy => ⟨hs y, hL ⟨y, hy, rfl⟩⟩) x (hcenter.trans_le (by positivity)) t ht).1

/-- A negative value persists to the right by continuity. No earlier empty
phase is possible, since global nonnegativity persists by the range bound. -/
theorem extinctionCriterion {ρ σ : Field N} {g : Force N} {w : Signal}
    {U : Y N → ℝ} {c : ℝ} (hN : 2 ≤ N) (hρ : NormData ρ) (hc : 0 < c)
    (hg : LocalForce σ g) (hw : Continuous w)
    (hu : Continuous U) (hr : RangeBound ρ g σ w c U)
    (hi : ∃ x, U (x,0) < 0) :
    0 < lifetime U ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < lifetime U ↔ ∃ x, U (x,t) < 0 := by
  have hlt (t : ℝ≥0) (h : ∃ x, U (x,t) < 0) : (t : ℝ≥0∞) < lifetime U := by
    obtain ⟨x, hx⟩ := h
    have hV : Continuous fun u => U (x,u) := hu.comp (continuous_const.prodMk continuous_id)
    have hnear : {u | U (x,u) < 0} ∈ 𝓝 t := (isOpen_lt hV continuous_const).mem_nhds hx
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
      (mem_nhdsWithin_of_mem_nhds hnear)
    have hneg : U (x,b) < 0 := hsub (right_mem_Icc.mpr hb.le)
    refine (ENNReal.coe_lt_coe.mpr hb).trans_le ?_
    unfold lifetime
    refine le_iInf fun s => le_iInf fun _ => le_iInf fun hs => ENNReal.coe_le_coe.mpr ?_
    exact le_of_not_gt fun hsb => hneg.not_ge (nonnegativeAfter hN hρ hc hg hw hu hr hsb hs x)
  refine ⟨hlt 0 hi, fun t => ⟨?_, hlt t⟩⟩
  intro ht
  rcases (show 0 ≤ t from bot_le).eq_or_lt with h | h
  · rw [← h]
    exact hi
  by_contra! hnonneg
  apply ht.not_ge
  unfold lifetime
  exact iInf_le_of_le t (iInf_le_of_le h (iInf_le_of_le hnonneg le_rfl))

/-- The event of strict negativity somewhere is open in the space of fields. -/
theorem lifetimeMeasurable {Ω : Type*} [MeasurableSpace Ω] {U : Ω → C(Y N, ℝ)}
    (hm : StronglyMeasurable U)
    (he : ∀ ω, ∀ t : ℝ≥0, (t : ℝ≥0∞) < lifetime (U ω) ↔ ∃ x, U ω (x,t) < 0) :
    Measurable (fun ω => lifetime (U ω)) := by
  refine measurable_of_Ioi fun r => ?_
  by_cases hr : r = ∞
  · simp [hr]
  rw [← ENNReal.coe_toNNReal hr]
  let t := r.toNNReal
  let A (x : X N) : Set C(Y N, ℝ) := {V | V (x,t) < 0}
  have ho : IsOpen (⋃ x, A x) :=
    isOpen_iUnion fun x => isOpen_lt (continuous_eval_const (x,t)) continuous_const
  have heq : (fun ω => lifetime (U ω)) ⁻¹' Ioi (t : ℝ≥0∞) = U ⁻¹' (⋃ x, A x) := by
    ext ω
    rw [Set.mem_preimage, Set.mem_preimage, mem_iUnion]
    exact he ω t
  rw [heq]
  exact hm.measurable ho.measurableSet

end BCF
end
end

/- BcfLifetime.Regular -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

private theorem lifetimeWeightMonotone {M : ℝ} (hM : 0 ≤ M) :
    Monotone (cWeight M) := by
  intro a s has
  have h : (a : ℝ) ≤ s := has
  rcases hM.eq_or_lt with hM | hM
  · rw [← hM, cWeight_zero, cWeight_zero]
    exact Real.sqrt_le_sqrt h
  rw [cWeight_of_pos hM, cWeight_of_pos hM]
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_sub_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left h (by linarith))) _

/-- On a compact interval away from zero the force bounds can be fixed once,
and the weight is bounded below by its value at the left endpoint. -/
theorem regularFromBound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → ℝ≥0∞} (hm : Measurable T)
    {σ : Field N} {g : Force N} {β c C : ℝ} (hg : LocalForce σ g)
    (hβ : 0 < β) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ s t : ℝ≥0, 0 < s → s < t → ∀ G M : ℝ, 0 ≤ G → 0 ≤ M →
      (∀ᵐ u ∂(volume.restrict (Icc 0 (t : ℝ))), Bounds σ g G M u) →
      μ.real (lifetimeWindow T s t) ≤ C / (β * cWeight M s * Real.sqrt (2 * Real.pi)) *
        (8 * Real.sqrt (((t : ℝ) - s) * ((N : ℝ) / c + β^2 / c^2)) +
          4 * G * ((t : ℝ) - s) / c)) :
    LifetimeRegular μ T := by
  intro a b ha hab
  obtain ⟨G, M, hG, hM, hb⟩ := hg.2 _ (NNReal.coe_pos.mpr (ha.trans hab))
  let D := (N : ℝ) / c + β^2 / c^2
  let L := C / (β * cWeight M a * Real.sqrt (2 * Real.pi))
  let K := L * (8 * Real.sqrt D + 4 * G * Real.sqrt b / c)
  have hwa := cWeight_pos M ha
  have hL : 0 ≤ L := by unfold L; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  let A (t : ℝ≥0) := {ω | T ω ≤ (t : ℝ≥0∞)}
  have hinc (s t : ℝ≥0) (has : a ≤ s) (htb : t ≤ b) (hst : s < t) :
      |μ.real (A t) - μ.real (A s)| ≤ K * Real.sqrt |(t : ℝ) - (s : ℝ)| := by
    have hsub : A s ⊆ A t := fun _ hω => le_trans hω (ENNReal.coe_le_coe.mpr hst.le)
    have hms : MeasurableSet (A s) := measurableSet_le hm measurable_const
    have hdiff : A t \ A s = lifetimeWindow T s t := by
      ext ω
      simp only [A, lifetimeWindow, Set.mem_sdiff, mem_ofPred_eq, not_le, and_comm]
    have hd : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst.le)
    have hdb : (t : ℝ) - s ≤ b := (sub_le_self _ s.coe_nonneg).trans htb
    have hlin : (t : ℝ) - s ≤ Real.sqrt b * Real.sqrt ((t : ℝ) - s) :=
      (Real.mul_self_sqrt hd).symm.trans_le
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdb) (Real.sqrt_nonneg _))
    have hfac : C / (β * cWeight M s * Real.sqrt (2 * Real.pi)) ≤ L :=
      div_le_div_of_nonneg_left hC.le (by positivity)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (lifetimeWeightMonotone hM has) hβ.le) (Real.sqrt_nonneg _))
    rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hsub)), abs_of_nonneg hd,
      ← measureReal_sdiff hsub hms, hdiff]
    refine (h s t (ha.trans_le has) hst G M hG hM (ae_mono (Measure.restrict_mono_set volume
      (Icc_subset_Icc_right (show (t : ℝ) ≤ b from htb))) hb)).trans ?_
    have hterm : 4 * G * ((t : ℝ) - s) / c ≤
        4 * G * (Real.sqrt b * Real.sqrt ((t : ℝ) - s)) / c :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlin (by positivity)) hc.le
    refine (mul_le_mul hfac (add_le_add le_rfl hterm) (by positivity) hL).trans_eq ?_
    rw [Real.sqrt_mul hd]
    unfold K D
    ring
  refine ⟨K, hK, ?_⟩
  intro s hs t ht
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact hinc s t hs.1 ht.2 hst
  · simp
  · rw [abs_sub_comm, abs_sub_comm (t : ℝ)]
    exact hinc t s ht.1 hs.2 hts

/-- Taking both force bounds equal to zero gives the stated scale-invariant
estimate. Finiteness of the lifetime is supplied separately. -/
theorem unforcedFromBound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → ℝ≥0∞} {σ : Field N} {β c C : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hC : 0 < C) (hfin : ∀ᵐ ω ∂μ, T ω < ∞)
    (h : ForcedLifetime μ T σ 0 β c C) :
    UnforcedLifetime μ T N β c C := by
  refine ⟨hfin, ?_⟩
  intro s t hs hst
  have hd : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst.le)
  have hs' : 0 < (s : ℝ) := hs
  have hsplit : (N : ℝ) / c + β^2 / c^2 =
      β^2 * ((N : ℝ) / (β^2 * c) + 1 / c^2) := by
    field_simp
  refine (h.2.2 s t hs hst 0 0 le_rfl le_rfl
    (Eventually.of_forall fun _ => by simp [Bounds])).trans_eq ?_
  rw [cWeight_zero, mul_zero, zero_mul, zero_div, add_zero, Real.sqrt_mul hd, hsplit,
    Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le, Real.sqrt_div hd]
  field_simp

end BCF
end
end

/- BcfLifetime.FirstTwo -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

theorem lifetimeFirstTwo {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {φ ψ : Field N} {g : Force N} {E : Set (X N)} {β c C : ℝ}
    (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (h₁ : CMNP.existsLip φ) (h₂ : CMNP.compare φ) (hcv : CMNP.converges φ ψ)
    (hg : LocalForce (polar ψ) g)
    (hbd : Bornology.IsBounded E) (hcl : IsClosed E) (hne : (interior E).Nonempty)
    (hβ : 0 < β) (hc : 0 < c) (hcC : c ≤ C)
    (hcomp : ∀ x, c * polar φ x ≤ polar ψ x ∧ polar ψ x ≤ C * polar φ x) :
    ∃ W : Ω → PathSpace, StronglyMeasurable W ∧ HasLaw W wienerMeasure μ ∧
    (∀ ω, W ω 0 = 0) ∧ (∀ᵐ ω ∂μ, ∀ s, W ω s = B s ω) ∧
    (∃ J, IsSolver φ J) ∧ ∀ J, IsSolver φ J →
    ∃ S : FlowMap N, Continuous S ∧
      (∀ w : PathSpace, GoodPath w →
        HasLimit (polar ψ) J g (sd (polar ψ) E) w (S w)) ∧
      let T := fun ω => lifetime (S (β • W ω))
      Measurable T ∧
      (∀ ω, ∀ t : ℝ≥0, (t : ℝ≥0∞) < T ω ↔ ∃ x, S (β • W ω) (x,t) < 0) ∧
      ForcedLifetime μ T (polar ψ) g β c C ∧
      (g = 0 → UnforcedLifetime μ T N β c C) := by
  have he : ProperPhase E := by
    let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    refine ⟨hne.mono interior_subset, nonempty_compl.mpr (fun h => ?_)⟩
    rw [h] at hbd
    exact NormedSpace.unbounded_univ ℝ (X N) hbd
  have hσ := hψ.polar_norm
  obtain ⟨_,hsd⟩ := sd_lip hσ he
  obtain ⟨W,hm,h0,_,hi,hbrow⟩ := wienerTransfer hB
  have hw : HasLaw W wienerMeasure μ :=
    ⟨hm.measurable.aemeasurable,eq_wienerMeasure_iff_isBrownianReal.mpr hbrow⟩
  refine ⟨W,hm,hw,h0,hi,existsSolver h₁,?_⟩
  intro J hj
  obtain ⟨S,hs,_,hl,h⟩ := lemma41 hN hφ hψ hj h₂ hcv hg hsd.uniformContinuous
  have hlim := fun w hw => (hl w hw).1
  refine ⟨S,hs,hlim,?_⟩
  let T := fun ω => lifetime (S (β • W ω))
  have hgW (ω : Ω) : GoodPath (β • W ω : PathSpace) :=
    ⟨(β • W ω : PathSpace).continuous, by simp [h0]⟩
  have hfull (ω : Ω) := hlim _ (hgW ω)
  obtain ⟨l,_,hl0,_,hlo⟩ := hσ.equiv
  obtain ⟨x,hx⟩ := hne
  have hneg (ω : Ω) : S (β • W ω) (x,0) < 0 := by
    rw [(hfull ω).trace x]
    exact (sd_neg_iff hσ hσ.continuous ⟨l,hl0,fun y => (hlo y).1⟩ he x).mpr hx
  have hcrit (ω : Ω) := extinctionCriterion hN hφ.polar_norm hc hg (hgW ω).1
    (S (β • W ω)).continuous (rangePersists hN hφ hσ hj h₂ hg hc (fun y => (hcomp y).1)
      hsd.continuous (hfull ω)) ⟨x,hneg ω⟩
  have htm : Measurable T := lifetimeMeasurable
    (hs.comp_stronglyMeasurable (hm.const_smul β)) (fun ω => (hcrit ω).2)
  have hC := hc.trans_le hcC
  have hbdForced : ∀ s t : ℝ≥0, 0 < s → s < t → ∀ G M : ℝ, 0 ≤ G → 0 ≤ M →
      (∀ᵐ u ∂(volume.restrict (Icc 0 (t : ℝ))), Bounds (polar ψ) g G M u) →
      μ.real (lifetimeWindow T s t) ≤ C / (β * cWeight M s * Real.sqrt (2 * Real.pi)) *
        (8 * Real.sqrt (((t : ℝ) - s) * ((N : ℝ) / c + β^2 / c^2)) +
          4 * G * ((t : ℝ) - s) / c) := by
    intro s t hs0 hst G M hG hM hb
    obtain ⟨H,A,Z,hsp,hf,hr,_⟩ :=
      h β M G t s hβ hM hs0 (NNReal.coe_le_coe.mpr hst.le) hb
    exact forcedWindow hm hw h0 hN hφ hψ hj h₂ hg he hβ hc hC hcomp hs hlim
      (fun ω => (hcrit ω).2) hs0 hst hG hM hb hsp hf hr
  have hf : ForcedLifetime μ T (polar ψ) g β c C :=
    ⟨ae_of_all _ (fun ω => (hcrit ω).1),regularFromBound htm hg hβ hc hC hbdForced,hbdForced⟩
  refine ⟨htm,fun ω => (hcrit ω).2,hf,?_⟩
  intro hg0
  rw [hg0] at hf
  refine unforcedFromBound hβ hc hC ?_ hf
  have hK := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hcl,hbd⟩
  obtain ⟨R,hr⟩ := hK.bddAbove_image hσ.continuous.continuousOn
  have hR : ∀ y ∈ E, polar ψ y ≤ R := fun y hy => hr ⟨y,hy,rfl⟩
  filter_upwards [hw.ae (wienerExceeds (R/β))] with ω hω
  obtain ⟨s,hpos⟩ := hω
  apply lt_of_le_of_lt (b := (s : ℝ≥0∞)) _ ENNReal.coe_lt_top
  apply le_of_not_gt
  intro ht
  obtain ⟨y,hy⟩ := (hcrit ω).2 s |>.mp ht
  have hb : ∀ᵐ u ∂(volume.restrict (Icc 0 (s:ℝ))), Bounds (polar ψ) g 0 0 u :=
    ae_of_all _ fun u => by simp [hg0, Bounds]
  have hest := outsideEstimate hN hφ hσ hj h₂ hg hb he hR (hgW ω) (hfull ω) y
    (t := s) le_rfl
  change polar ψ y - R + β * W ω s - 0 * (s:ℝ) ≤ _ at hest
  linarith [hσ.1 y, (div_lt_iff₀ hβ).mp hpos]

end BCF
end
end

/- BcfLifetime.Moment -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF

/-- The layer-cake formula for the p-th power of a finite a.e. lifetime. -/
private lemma lifetime_moment_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → ℝ≥0∞} (hm : Measurable T) (hfin : ∀ᵐ ω ∂μ, T ω < ∞)
    {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, (T ω) ^ p ∂μ) =
      ∫⁻ t in Ioi (0 : ℝ), μ {ω | ENNReal.ofReal (t ^ p⁻¹) < T ω} := by
  let f := fun ω => (T ω).toReal ^ p
  have hn : 0 ≤ᵐ[μ] f := ae_of_all _ fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hf : Measurable f := hm.ennreal_toReal.pow measurable_const
  have he : (fun ω => (T ω) ^ p) =ᵐ[μ] fun ω => ENNReal.ofReal (f ω) := by
    filter_upwards [hfin] with ω hω
    dsimp only [f]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal hω.ne]
  rw [lintegral_congr_ae he, lintegral_eq_lintegral_meas_lt μ hn hf.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  apply measure_congr
  filter_upwards [hfin] with ω hω
  change t < (T ω).toReal ^ p ↔ ENNReal.ofReal (t ^ p⁻¹) < T ω
  rw [ENNReal.ofReal_lt_iff_lt_toReal (Real.rpow_nonneg ht.le _) hω.ne,
    Real.rpow_inv_lt_iff_of_pos ht.le ENNReal.toReal_nonneg hp]

/-- At scale a, the comparison law is the law of a divided by a unit-rate gamma variable. -/
private lemma gamma_tail_cutoff {α a p : ℝ} (hα : 0 < α) (ha : 0 < a) (hp : 0 < p) :
    (∫⁻ t in Ioi (0 : ℝ), gammaMeasure α 1 (Iio (a / t ^ p⁻¹))) < ∞ ↔ p < α := by
  let f := fun x : ℝ => (a / x) ^ p
  have hx := Probability.ae_pos_gammaMeasure α 1
  have hn : 0 ≤ᵐ[gammaMeasure α 1] f := by
    filter_upwards [hx] with x h
    exact Real.rpow_nonneg (div_nonneg ha.le h.le) _
  have hf : Measurable f := by unfold f; fun_prop
  have he : (∫⁻ t in Ioi (0 : ℝ), gammaMeasure α 1 (Iio (a / t ^ p⁻¹))) =
      ∫⁻ x, ENNReal.ofReal (f x) ∂gammaMeasure α 1 := by
    rw [lintegral_eq_lintegral_meas_lt _ hn hf.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    apply measure_congr
    filter_upwards [hx] with x h
    change x < a / t ^ p⁻¹ ↔ t < (a / x) ^ p
    rw [lt_div_comm₀ h (Real.rpow_pos_of_pos ht _),
      Real.rpow_inv_lt_iff_of_pos ht.le (div_nonneg ha.le h.le) hp]
  have hpow : f =ᵐ[gammaMeasure α 1] fun x => a ^ p * x ^ (-p) := by
    filter_upwards [hx] with x h
    dsimp only [f]
    rw [Real.div_rpow ha.le h.le, Real.rpow_neg h.le, div_eq_mul_inv]
  have hu := isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos ha p).ne'
  rw [he, ← hasFiniteIntegral_iff_ofReal hn]
  have hi : HasFiniteIntegral f (gammaMeasure α 1) ↔ Integrable f (gammaMeasure α 1) :=
    ⟨fun h => ⟨hf.aestronglyMeasurable, h⟩, Integrable.hasFiniteIntegral⟩
  rw [hi, integrable_congr hpow, integrable_const_mul_iff hu,
    Probability.integrable_rpow_gammaMeasure_iff hα one_pos, neg_lt_neg_iff]

theorem momentCutoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → ℝ≥0∞} (hm : Measurable T) (hfin : ∀ᵐ ω ∂μ, T ω < ∞)
    {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hb : 0 < b)
    (htail : ∀ t : ℝ≥0, 0 < t →
      gammaMeasure α 1 (Iio (a / (t : ℝ))) ≤ μ {ω | (t : ℝ≥0∞) < T ω} ∧
      μ {ω | (t : ℝ≥0∞) < T ω} ≤ gammaMeasure α 1 (Iio (b / (t : ℝ)))) :
    ∀ p : ℝ, 0 < p → ((∫⁻ ω, (T ω) ^ p ∂μ) < ∞ ↔ p < α) := by
  intro p hp
  rw [lifetime_moment_tail hm hfin hp]
  have hc (t : ℝ) (ht : 0 < t) :
      gammaMeasure α 1 (Iio (a / t ^ p⁻¹)) ≤ μ {ω | ENNReal.ofReal (t ^ p⁻¹) < T ω} ∧
      μ {ω | ENNReal.ofReal (t ^ p⁻¹) < T ω} ≤ gammaMeasure α 1 (Iio (b / t ^ p⁻¹)) := by
    have hu := Real.rpow_pos_of_pos ht p⁻¹
    have h := htail (Real.toNNReal (t ^ p⁻¹)) (Real.toNNReal_pos.mpr hu)
    simpa only [Real.coe_toNNReal _ hu.le, ENNReal.ofReal] using h
  constructor
  · intro h
    apply (gamma_tail_cutoff hα ha hp).mp
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) h
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hc t ht).1
  · intro h
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) ((gamma_tail_cutoff hα hb hp).mpr h)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hc t ht).2

end BCF
end
end

/- BcfLifetime.Walk -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

def criticalSize (n : ℕ) (h : ℝ) : ℝ := Real.sqrt (((n : ℝ) + 1) * h)

def radiusUpdate (n : ℕ) (h r b : ℝ) : ℝ :=
  let a := criticalSize n h
  let k := (n : ℝ) - 1
  if 0 < r ∧ a + k * h / a ≤ r - b then
    ((r - b) + Real.sqrt ((r-b)^2 - 4 * (k*h))) / 2
  else 0

def wulffRegion (ρ : Field N) (r : ℝ) : Set (X N) :=
  {x | 0 < r ∧ ρ x ≤ r}

def radiusWalk (n : ℕ) (h : ℝ) (w : Signal) (r : ℝ) : ℕ → ℝ :=
  Nat.rec r fun j y => radiusUpdate n h y (w (((j:ℝ)+1)*h).toNNReal - w ((j:ℝ)*h).toNNReal)

end BCF
end
end

/- BcfLifetime.Kernel -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

def lifetimeShape (n : ℕ) (β : ℝ) : ℝ := 1/2 + ((n : ℝ) - 1)/β^2

def heatTail (n : ℕ) (β r t : ℝ) : ℝ :=
  (gammaMeasure (lifetimeShape n β) 1).real (Iio (r^2 / (2 * β^2 * t)))

def walkChance (n : ℕ) (β h : ℝ) : ℕ → ℝ → ℝ :=
  Nat.rec (fun r => if 0 < r then 1 else 0)
    fun _ p r => ∫ z : ℝ, p (radiusUpdate n h r (β * Real.sqrt h * z)) ∂gaussianReal 0 1

end BCF
end
end

/- BcfLifetime.Heat -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF

variable {N : ℕ}

theorem lifetimeShape_pos (hN : 2 ≤ N) (β : ℝ) : 0 < lifetimeShape N β := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  unfold lifetimeShape
  exact add_pos_of_pos_of_nonneg (by norm_num)
    (div_nonneg (sub_nonneg.mpr hn) (sq_nonneg β))

theorem heatTail_eq (hN : 2 ≤ N) (β r t : ℝ) :
    heatTail N β r t = regularizedGamma (lifetimeShape N β) (r^2 / (2 * β^2 * t)) := by
  rw [heatTail, measureReal_congr Iio_ae_eq_Iic,
    Probability.measureReal_Iic_gammaMeasure (lifetimeShape_pos hN β) one_pos, one_mul]

theorem heatTail_nonneg (hN : 2 ≤ N) (β r t : ℝ) : 0 ≤ heatTail N β r t := by
  rw [heatTail_eq hN]
  exact regularizedGamma_nonneg _ _

theorem heatTail_le_one (hN : 2 ≤ N) (β r t : ℝ) : heatTail N β r t ≤ 1 := by
  rw [heatTail_eq hN]
  exact regularizedGamma_le_one _ _

theorem heatTail_zero (hN : 2 ≤ N) (β t : ℝ) : heatTail N β 0 t = 0 := by
  rw [heatTail_eq hN, zero_pow (by decide : 2 ≠ 0), zero_div]
  exact regularizedGamma_eq_zero_of_nonpos_right _ le_rfl

theorem heatTail_mono_radius (hN : 2 ≤ N) (β : ℝ) {r R t : ℝ}
    (ht : 0 < t) (hr : 0 ≤ r) (hrR : r ≤ R) :
    heatTail N β r t ≤ heatTail N β R t := by
  rw [heatTail_eq hN, heatTail_eq hN]
  exact regularizedGamma_monotone _
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr hrR 2) (by positivity))

theorem heatTail_anti_time (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) (r : ℝ)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    heatTail N β r t ≤ heatTail N β r s := by
  rw [heatTail_eq hN, heatTail_eq hN]
  exact regularizedGamma_monotone _ (div_le_div_of_nonneg_left (sq_nonneg _)
    (by positivity) (mul_le_mul_of_nonneg_left hst (by positivity)))

theorem heatTail_continuousAt (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) (r : ℝ)
    {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun z : ℝ × ℝ => heatTail N β z.1 z.2) (r, t) := by
  simp_rw [heatTail_eq hN]
  have hc : ContinuousAt (fun z : ℝ × ℝ => z.1^2 / (2 * β^2 * z.2)) (r, t) := by
    fun_prop (disch := positivity)
  exact (continuous_regularizedGamma _).continuousAt.comp hc

theorem heatTail_tendsto_zero_time (hN : 2 ≤ N) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    Tendsto (heatTail N β r) (𝓝[>] 0) (𝓝 1) := by
  have hu : Tendsto (fun t : ℝ => r^2 / (2 * β^2 * t)) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv, mul_inv, mul_assoc] using
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop
        (show 0 < r^2 / (2 * β^2) by positivity)
  exact ((tendsto_regularizedGamma_atTop (lifetimeShape_pos hN β)).comp hu).congr
    fun t => (heatTail_eq hN β r t).symm

theorem heatTail_tendsto_infty_radius (hN : 2 ≤ N) {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    Tendsto (fun r => heatTail N β r t) atTop (𝓝 1) := by
  have hu : Tendsto (fun r : ℝ => r^2 / (2 * β^2 * t)) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by positivity)
  exact ((tendsto_regularizedGamma_atTop (lifetimeShape_pos hN β)).comp hu).congr
    fun r => (heatTail_eq hN β r t).symm

end BCF
end
end

/- BcfLifetime.Natural -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

/-- One inscribed and one enclosing Wulff ball with positive radii suffice
to determine the full moment threshold from the two tail estimates. -/
theorem naturalLifetimeOfTails {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → ℝ≥0∞}
    {ρ : Field N} {E : Set (X N)} {β : ℝ} (hN : 2 ≤ N) (hρ : NormData ρ)
    (hbd : Bornology.IsBounded E) (hcl : IsClosed E) (hne : (interior E).Nonempty)
    (hβ : 0 < β) (hm : Measurable T) (hfin : ∀ᵐ ω ∂μ, T ω < ∞)
    (htail : ∀ (x y : X N) (r R : ℝ), 0 < r →
      {z | ρ (z-x) ≤ r} ⊆ E → E ⊆ {z | ρ (z-y) ≤ R} →
      ∀ t : ℝ≥0, 0 < t →
        gammaMeasure (lifetimeShape N β) 1 (Iio (r^2 / (2 * β^2 * (t : ℝ)))) ≤ μ {ω | (t : ℝ≥0∞) < T ω} ∧
        μ {ω | (t : ℝ≥0∞) < T ω} ≤ gammaMeasure (lifetimeShape N β) 1 (Iio (R^2 / (2 * β^2 * (t : ℝ))))) :
    NaturalLifetime μ T ρ E β := by
  refine ⟨htail, ?_⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨d, hd, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨c, _, hc, _, hlo⟩ := hρ.equiv
  let r := c * d
  have hr : 0 < r := mul_pos hc hd
  have hin : {z | ρ (z - x) ≤ r} ⊆ E := by
    intro z hz
    apply hball
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (mul_le_mul_iff_right₀ hc).mp ((hlo (z - x)).1.trans hz)
  have hK := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hcl, hbd⟩
  obtain ⟨L, hL⟩ := hK.bddAbove_image hρ.continuous.continuousOn
  let R := max L 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hout : E ⊆ {z | ρ (z - 0) ≤ R} := by
    intro z hz
    change ρ (z - 0) ≤ R
    rw [sub_zero]
    exact (hL (mem_image_of_mem ρ hz)).trans (le_max_left _ _)
  refine momentCutoff hm hfin (lifetimeShape_pos hN β)
    (a := r^2 / (2 * β^2)) (b := R^2 / (2 * β^2)) (by positivity) (by positivity) ?_
  intro t ht
  rw [div_div, div_div]
  exact htail x 0 r R hr hin hout t ht

end BCF
end
end

/- BcfLifetime.Update -/
section
noncomputable section
namespace BCF
variable {N : ℕ}

/-- The larger quadratic root lies on the increasing branch, including at the threshold. -/
theorem radiusUpdateData (hN : 2 ≤ N) {h : ℝ} (hh : 0 < h) (r b : ℝ) :
    let a := criticalSize N h
    let k := (N : ℝ) - 1
    let u := radiusUpdate N h r b
    0 ≤ u ∧ (0 < u ↔ 0 < r ∧ a + k * h / a ≤ r - b) ∧
      (0 < u → a ≤ u ∧ u + k * h / u = r - b) := by
  intro a k u
  by_cases hs : 0 < r ∧ a + k * h / a ≤ r - b
  · have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have ha : 0 < a := Real.sqrt_pos_of_pos (mul_pos (by linarith) hh)
    have hbound : k * h ≤ (r - b - a) * a :=
      (div_le_iff₀ ha).mp (by linarith only [hs.2])
    have hd : (2 * a - (r - b)) ^ 2 ≤ (r - b) ^ 2 - 4 * (k * h) := by
      nlinarith only [hbound]
    have he : u = ((r - b) + Real.sqrt ((r - b) ^ 2 - 4 * (k * h))) / 2 :=
      ite_eq_left hs
    have hau : a ≤ u := by
      rw [he]
      linarith only [Real.le_sqrt_of_sq_le hd]
    have hu := ha.trans_le hau
    refine ⟨hu.le, ⟨fun _ => hs, fun _ => hu⟩, fun _ => ⟨hau, ?_⟩⟩
    have hsq := Real.sq_sqrt ((sq_nonneg _).trans hd)
    have hm : k * h / u = (r - b) - u := by
      apply (div_eq_iff hu.ne').mpr
      rw [he]
      linear_combination hsq / 4
    rw [hm]
    ring
  · have hu : u = 0 := ite_eq_right hs
    simp [hu, hs]

end BCF
end
end

/- BcfLifetime.Drift -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

theorem radiusShift (hN : 2 ≤ N) {h e : ℝ} (hh : 0 < h) (he : 0 < e)
    (ha : criticalSize N h ≤ e/2) (r b : ℝ) (hb : |b| ≤ e/2) :
    let u := radiusUpdate N h r b
    (0 < u → u + e ≤ r + e - b - ((N:ℝ)-1) / (r+e) * h) ∧
    (2*e ≤ r → 0 < u ∧ r - e - b - ((N:ℝ)-1) / (r-e) * h ≤ u - e ∧ u ≤ r - b) := by
  let k := (N:ℝ)-1
  let a := criticalSize N h
  let u := radiusUpdate N h r b
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hk : 0 ≤ k := by unfold k; linarith
  have ha0 : 0 < a := by unfold a criticalSize; positivity
  have hsq : a^2 = ((N:ℝ)+1)*h := Real.sq_sqrt (by positivity)
  have hc : k*h/a ≤ a := by
    rw [div_le_iff₀ ha0, ← sq, hsq]
    exact mul_le_mul_of_nonneg_right (by unfold k; linarith) hh.le
  obtain ⟨_,hiff,heq⟩ := radiusUpdateData hN hh r b
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  have hu (h : 0 < u) : u ≤ r-b := by
    have := (heq h).2
    exact this ▸ le_add_of_nonneg_right (div_nonneg (mul_nonneg hk hh.le) h.le)
  dsimp only
  constructor
  · intro hup
    have hle : u ≤ r+e := by linarith only [hu hup, hb1, he]
    have hm := div_le_div_of_nonneg_left (mul_nonneg hk hh.le) hup hle
    rw [div_mul_eq_mul_div]
    change u + e ≤ r+e-b-k*h/(r+e)
    have hrel : u + k*h/u = r-b := (heq hup).2
    linarith
  · intro hr
    have hup : 0 < u := hiff.mpr ⟨by linarith, by
      change a + k*h/a ≤ r-b
      change a ≤ _ at ha
      linarith⟩
    obtain ⟨hua,hrel⟩ := heq hup
    have hka : k*h/u ≤ a :=
      (div_le_div_of_nonneg_left (mul_nonneg hk hh.le) ha0 hua).trans hc
    change u + k*h/u = r-b at hrel
    change a ≤ _ at ha
    have hmin : r-e ≤ u := by linarith
    have hm := div_le_div_of_nonneg_left (mul_nonneg hk hh.le) (by linarith : 0 < r-e) hmin
    refine ⟨hup,?_,hu hup⟩
    rw [div_mul_eq_mul_div]
    change r-e-b-k*h/(r-e) ≤ u-e
    linarith

end BCF
end
end

/- BcfLifetime.HeatPDE -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF

variable {N : ℕ}

def heatDensity (n : ℕ) (β r t : ℝ) : ℝ :=
  let u := r^2 / (2 * β^2 * t)
  let α := lifetimeShape n β
  u ^ (α - 1) * Real.exp (-u) / Real.Gamma α

def heatTailR (n : ℕ) (β r t : ℝ) : ℝ :=
  heatDensity n β r t * (r / (β^2 * t))

def heatTailRR (n : ℕ) (β r t : ℝ) : ℝ :=
  heatDensity n β r t * ((2 * lifetimeShape n β - 1) / (β^2 * t) - (r / (β^2 * t))^2)

def heatTailT (n : ℕ) (β r t : ℝ) : ℝ :=
  heatDensity n β r t * (-(r^2) / (2 * β^2 * t^2))

private lemma radialArgument_deriv (β r t : ℝ) :
    HasDerivAt (fun x => x^2 / (2 * β^2 * t)) (r / (β^2 * t)) r := by
  refine (((hasDerivAt_id' r).fun_pow 2).div_const _).congr_deriv ?_
  norm_num
  ring

private lemma timeArgument_deriv {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun s => r^2 / (2 * β^2 * s)) (-(r^2) / (2 * β^2 * t^2)) t := by
  refine ((hasDerivAt_const t (r^2)).fun_div
    ((hasDerivAt_id' t).const_mul (2 * β^2)) (by positivity)).congr_deriv ?_
  field_simp
  ring

private lemma density_deriv (α : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x => x ^ (α - 1) * Real.exp (-x) / Real.Gamma α)
      (u ^ (α - 1) * Real.exp (-u) / Real.Gamma α * ((α - 1) / u - 1)) u := by
  have hp := Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hu.ne')
  refine ((hp.fun_mul (hasDerivAt_id' u).fun_neg.exp).div_const _).congr_deriv ?_
  rw [Real.rpow_sub_one hu.ne' (α - 1)]
  ring

private lemma density_continuousAt (N : ℕ) {β r t : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (ht : 0 < t) :
    ContinuousAt (fun z : ℝ × ℝ => heatDensity N β z.1 z.2) (r, t) := by
  let u := fun z : ℝ × ℝ => z.1^2 / (2 * β^2 * z.2)
  have hc : ContinuousAt u (r, t) := by unfold u; fun_prop (disch := positivity)
  have hu : 0 < u (r,t) := by unfold u; positivity
  have hp := hc.rpow_const (p := lifetimeShape N β - 1) (Or.inl hu.ne')
  exact (hp.fun_mul (Real.continuous_exp.continuousAt.comp hc.fun_neg)).div_const _

theorem heatTail_hasDerivAt_radius (hN : 2 ≤ N) {β r t : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (fun x => heatTail N β x t) (heatTailR N β r t) r := by
  have hu : 0 < r^2 / (2 * β^2 * t) := by positivity
  simp_rw [heatTail_eq hN]
  exact (hasDerivAt_regularizedGamma (lifetimeShape_pos hN β) hu).comp r
    (radialArgument_deriv β r t)

theorem heatTail_hasDerivAt_time (hN : 2 ≤ N) {β r t : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (heatTail N β r) (heatTailT N β r t) t := by
  have hu : 0 < r^2 / (2 * β^2 * t) := by positivity
  rw [show heatTail N β r =
      (fun s => regularizedGamma (lifetimeShape N β) (r^2 / (2 * β^2 * s))) from
    funext (heatTail_eq hN β r)]
  exact (hasDerivAt_regularizedGamma (lifetimeShape_pos hN β) hu).comp t
    (timeArgument_deriv hβ ht r)

theorem heatTailR_hasDerivAt_radius (N : ℕ) {β r t : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (fun x => heatTailR N β x t) (heatTailRR N β r t) r := by
  have hu : 0 < r^2 / (2 * β^2 * t) := by positivity
  have hd₀ := (density_deriv (lifetimeShape N β) hu).comp r (radialArgument_deriv β r t)
  have hd : HasDerivAt (fun x => heatDensity N β x t)
      (heatDensity N β r t * ((lifetimeShape N β - 1) / (r^2 / (2 * β^2 * t)) - 1) *
        (r / (β^2 * t))) r := hd₀
  refine (hd.fun_mul ((hasDerivAt_id' r).div_const (β^2 * t))).congr_deriv ?_
  unfold heatTailRR
  field_simp
  ring

theorem heatTailR_continuousAt (N : ℕ) {β r t : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (ht : 0 < t) :
    ContinuousAt (fun z : ℝ × ℝ => heatTailR N β z.1 z.2) (r, t) := by
  unfold heatTailR
  refine (density_continuousAt N hβ hr ht).fun_mul ?_
  fun_prop (disch := positivity)

theorem heatTailRR_continuousAt (N : ℕ) {β r t : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (ht : 0 < t) :
    ContinuousAt (fun z : ℝ × ℝ => heatTailRR N β z.1 z.2) (r, t) := by
  unfold heatTailRR
  refine (density_continuousAt N hβ hr ht).fun_mul ?_
  fun_prop (disch := positivity)

theorem heatTailT_continuousAt (N : ℕ) {β r t : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (ht : 0 < t) :
    ContinuousAt (fun z : ℝ × ℝ => heatTailT N β z.1 z.2) (r, t) := by
  unfold heatTailT
  refine (density_continuousAt N hβ hr ht).fun_mul ?_
  fun_prop (disch := positivity)

theorem heatTail_pde (N : ℕ) {β r t : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (ht : 0 < t) :
    heatTailT N β r t = β^2 / 2 * heatTailRR N β r t - ((N : ℝ) - 1) / r * heatTailR N β r t := by
  unfold heatTailT heatTailR heatTailRR lifetimeShape
  field_simp
  ring

end BCF
end
end

/- BcfLifetime.Taylor -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

private theorem linearMean (f g : ℝ → ℝ)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (g s) s) :
    ∃ c ∈ Icc (0:ℝ) 1, f 1 - f 0 = g c := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => hf s (Ioo_subset_Icc_self hs))
  exact ⟨c,Ioo_subset_Icc_self hc,by simpa using he.symm⟩

private theorem quadraticMean (f g k : ℝ → ℝ)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt g (k s) s) :
    ∃ c ∈ Icc (0:ℝ) 1, f 1 = f 0 + g 0 + k c / 2 := by
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun x => f x - x * g 0) (g s - g 0) s := by
    simpa using! (hf s hs).sub ((hasDerivAt_id' s).mul_const (g 0))
  obtain ⟨a,ha,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun x => f x - x * g 0) (fun x => g x - g 0) zero_lt_one
    (fun s hs => (hp s hs).continuousAt.continuousWithinAt)
    (fun s hs => hp s (Ioo_subset_Icc_self hs)) (fun s => s^2) (fun s => 2*s)
    (by fun_prop) (fun s _ => by simpa using! (hasDerivAt_id' s).pow 2)
  have hc : Icc (0:ℝ) a ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ha.2.le
  obtain ⟨b,hb,hb'⟩ := exists_hasDerivAt_eq_slope g k ha.1
    (fun s hs => (hg s (hc hs)).continuousAt.continuousWithinAt)
    (fun s hs => hg s (hc (Ioo_subset_Icc_self hs)))
  rw [sub_zero, eq_div_iff ha.1.ne'] at hb'
  refine ⟨b,hc (Ioo_subset_Icc_self hb),mul_right_cancel₀ ha.1.ne' ?_⟩
  linarith

private abbrev TaylorBox := (ℝ × ℝ) × ℝ

private def smallTaylor (N : ℕ) (β ε : ℝ) (x : ℝ × ℝ) (z : TaylorBox) : Prop :=
  let r := z.1.1
  let t := z.1.2
  let s := z.2
  let b := x.1
  let h := x.2
  let D := ((N : ℝ) - 1) / r
  0 < r - s*b ∧ 0 < r - b - s*(D*h) ∧
  |heatTailRR N β (r - s*b) t - heatTailRR N β r t| < ε ∧
  |D * (heatTailR N β (r - b - s*(D*h)) t - heatTailR N β r t)| < ε/2 ∧
  |heatTailT N β r (t + s*h) - heatTailT N β r t| < ε/2

private theorem smallTaylor_near {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (N : ℕ)
    (z : TaylorBox) (hr : 0 < z.1.1) (ht : 0 < z.1.2) :
    ∀ᶠ p : (ℝ × ℝ) × TaylorBox in 𝓝 ((0,0),z), smallTaylor N β ε p.1 p.2 := by
  let P := (ℝ × ℝ) × TaylorBox
  let p₀ : P := ((0,0),z)
  let r := fun p : P => p.2.1.1
  let t := fun p : P => p.2.1.2
  let D := fun p : P => ((N : ℝ)-1) / r p
  let u := fun p : P => r p - p.2.2 * p.1.1
  let v := fun p : P => r p - p.1.1 - p.2.2 * (D p * p.1.2)
  let w := fun p : P => t p + p.2.2 * p.1.2
  have hr' : r p₀ ≠ 0 := hr.ne'
  have cr : ContinuousAt r p₀ := by unfold r; fun_prop
  have ct : ContinuousAt t p₀ := by unfold t; fun_prop
  have cD : ContinuousAt D p₀ := continuousAt_const.div cr hr'
  have cu : ContinuousAt u p₀ := by unfold u; fun_prop
  have cv : ContinuousAt v p₀ := by unfold v; fun_prop
  have cw : ContinuousAt w p₀ := by unfold w; fun_prop
  have hu : u p₀ = r p₀ := by simp [u,p₀]
  have hv : v p₀ = r p₀ := by simp [v,p₀]
  have hw : w p₀ = t p₀ := by simp [w,p₀]
  have h1 := heatTailRR_continuousAt N hβ hr ht
  have h2 := heatTailR_continuousAt N hβ hr ht
  have h3 := heatTailT_continuousAt N hβ hr ht
  have c1 :=
    ((ContinuousAt.comp (g := fun z : ℝ × ℝ => heatTailRR N β z.1 z.2) (f := fun p => (u p,t p)) (x := p₀)
      (by rw [hu]; exact h1) (cu.prodMk ct)).sub
        (h1.comp (x := p₀) (f := fun p => (r p,t p)) (cr.prodMk ct))).abs
  have c2 :=
    (cD.mul ((ContinuousAt.comp (g := fun z : ℝ × ℝ => heatTailR N β z.1 z.2) (f := fun p => (v p,t p)) (x := p₀)
      (by rw [hv]; exact h2) (cv.prodMk ct)).sub
        (h2.comp (x := p₀) (f := fun p => (r p,t p)) (cr.prodMk ct)))).abs
  have c3 :=
    ((ContinuousAt.comp (g := fun z : ℝ × ℝ => heatTailT N β z.1 z.2) (f := fun p => (r p,w p)) (x := p₀)
      (by rw [hw]; exact h3) (cr.prodMk cw)).sub
        (h3.comp (x := p₀) (f := fun p => (r p,t p)) (cr.prodMk ct))).abs
  exact (cu.tendsto.eventually_const_lt (show 0 < u p₀ by rw [hu]; exact hr)).and
    ((cv.tendsto.eventually_const_lt (show 0 < v p₀ by rw [hv]; exact hr)).and
    ((c1.tendsto.eventually (gt_mem_nhds (show _ < ε by simp [Function.comp_def, hu,hε]))).and
    ((c2.tendsto.eventually (gt_mem_nhds (show _ < ε/2 by simp [Function.comp_def, hv,half_pos hε]))).and
    (c3.tendsto.eventually (gt_mem_nhds (show _ < ε/2 by simp [Function.comp_def, hw,half_pos hε]))))))

theorem heatTaylor (hN : 2 ≤ N) {β d L τ ε : ℝ} (hβ : 0 < β) (hd : 0 < d)
    (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ η > 0, ∀ r ∈ Icc d L, ∀ t ∈ Icc τ L, ∀ h ∈ Ioc (0 : ℝ) η, ∀ b : ℝ, |b| ≤ η →
      let y := r - b - ((N : ℝ) - 1) / r * h
      0 < y ∧
        |heatTail N β y t - (heatTail N β r (t+h) - heatTailR N β r t * b +
          heatTailRR N β r t / 2 * (b^2 - β^2*h))| ≤ ε * (h + b^2) := by
  let K := ((Icc d L ×ˢ Icc τ L) ×ˢ Icc (0:ℝ) 1)
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have he : ∀ᶠ x in 𝓝 ((0,0) : ℝ × ℝ), ∀ z ∈ K, smallTaylor N β ε x z :=
    hk.eventually_forall_of_forall_eventually fun z hz =>
      smallTaylor_near hβ hε N z (hd.trans_le hz.1.1.1) (hτ.trans_le hz.1.2.1)
  obtain ⟨η,hη,hh⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨η/2,half_pos hη,?_⟩
  rintro r hr t ht h ⟨hh0,hhs⟩ b hb
  have hr0 := hd.trans_le hr.1
  have ht0 := hτ.trans_le ht.1
  let D := ((N:ℝ)-1) / r
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :=
    hh (y := (b,h)) (by
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_of_pos hh0]
      exact ⟨by linarith, by linarith⟩) ((r,t),s) ⟨⟨hr,ht⟩,hs⟩
  have hdiff (s : ℝ) : HasDerivAt (fun x => r - x*b) (-b) s := by
    simpa using! ((hasDerivAt_id' s).mul_const b).const_sub r
  obtain ⟨a,ha,hae⟩ := quadraticMean (fun s => heatTail N β (r - s*b) t)
    (fun s => heatTailR N β (r - s*b) t * (-b))
    (fun s => heatTailRR N β (r - s*b) t * (-b) * (-b))
    (fun s hs => (heatTail_hasDerivAt_radius hN hβ (hp s hs).1 ht0).comp (h := fun s => r - s*b) s (hdiff s))
    (fun s hs => ((heatTailR_hasDerivAt_radius N hβ (hp s hs).1 ht0).comp (h := fun s => r - s*b) s
      (hdiff s)).mul_const (-b))
  obtain ⟨v,hv,hve⟩ := linearMean (fun s => heatTail N β (r-b-s*(D*h)) t)
    (fun s => heatTailR N β (r-b-s*(D*h)) t * (-(D*h))) (fun s hs =>
      (heatTail_hasDerivAt_radius hN hβ (hp s hs).2.1 ht0).comp (h := fun s => r-b-s*(D*h)) s
        (show HasDerivAt (fun x => r-b-x*(D*h)) (-(D*h)) s by
          simpa using! ((hasDerivAt_id' s).mul_const (D*h)).const_sub (r-b)))
  obtain ⟨w,hw,hwe⟩ := linearMean (fun s => heatTail N β r (t+s*h))
    (fun s => heatTailT N β r (t+s*h) * h) (fun s hs =>
      (heatTail_hasDerivAt_time hN hβ hr0 (add_pos_of_pos_of_nonneg ht0
        (mul_nonneg hs.1 hh0.le))).comp (h := fun s => t+s*h) s
        (show HasDerivAt (fun x => t+x*h) h s by
          simpa using! ((hasDerivAt_id' s).mul_const h).const_add t))
  simp only [one_mul, zero_mul, sub_zero, add_zero] at hae hve hwe
  have hpde : heatTailT N β r t = β^2 / 2 * heatTailRR N β r t -
      D * heatTailR N β r t := heatTail_pde N hβ hr0 ht0
  have h1 := abs_lt.mp (hp a ha).2.2.1
  have h2 := abs_lt.mp (hp v hv).2.2.2.1
  have h3 := abs_lt.mp (hp w hw).2.2.2.2
  have hy : 0 < r - b - D*h := by
    simpa only [one_mul] using (hp 1 (right_mem_Icc.mpr zero_le_one)).2.1
  refine ⟨hy,?_⟩
  change |heatTail N β (r-b-D*h) t - _| ≤ _
  change -(ε/2) < D * (heatTailR N β (r-b-v*(D*h)) t - heatTailR N β r t) ∧
    D * (heatTailR N β (r-b-v*(D*h)) t - heatTailR N β r t) < ε/2 at h2
  have htime := congrArg (fun y => y * h) hpde
  have hpos := mul_nonneg hε.le (sq_nonneg b)
  rw [abs_le]
  constructor
  · linarith only [hae,hve,hwe,htime,hpos,mul_le_mul_of_nonneg_right h1.1.le (sq_nonneg b),
      mul_le_mul_of_nonneg_right h2.2.le hh0.le,mul_le_mul_of_nonneg_right h3.2.le hh0.le]
  · linarith only [hae,hve,hwe,htime,hpos,mul_le_mul_of_nonneg_right h1.2.le (sq_nonneg b),
      mul_le_mul_of_nonneg_right h2.1.le hh0.le,mul_le_mul_of_nonneg_right h3.1.le hh0.le]

end BCF
end
end

/- BcfLifetime.Local -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

/-- Uniformly in the coefficients and in h ≤ 1, a fourth-order term
dominates the error outside the interval where the local estimate holds. -/
private theorem quarticOutside {β η K : ℝ} (hη : 0 < η) (hK : 0 ≤ K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (h c A B b : ℝ), 0 < h → h ≤ 1 → -1 ≤ c →
      |A| ≤ K → |B| ≤ K → η ≤ |b| →
      1 ≤ c + A*b + B*(b^2 - β^2*h) + D*b^4 := by
  let P := 2 + K + K * β^2
  have hP : 0 ≤ P := by unfold P; positivity
  let D := P / η^4 + 2 * K / η^2
  refine ⟨D, by unfold D; positivity, ?_⟩
  intro h c A B b hh h1 hc hA hB hb
  have hab : |A * b| ≤ K * (1 + b^2) := by
    rw [abs_mul]
    refine mul_le_mul hA ?_ (abs_nonneg _) hK
    nlinarith only [sq_nonneg (|b| - 1), sq_abs b, sq_nonneg b]
  have hBb : |B * (b^2 - β^2*h)| ≤ K * (b^2 + β^2) := by
    rw [abs_mul]
    refine mul_le_mul hB ((abs_sub _ _).trans ?_) (abs_nonneg _) hK
    rw [abs_of_nonneg (sq_nonneg b), abs_of_nonneg (by positivity : 0 ≤ β^2*h)]
    exact add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg β) h1)
  have hs : η^2 ≤ b^2 := ((sq_le_sq₀ hη.le (abs_nonneg b)).mpr hb).trans_eq (sq_abs b)
  have h4 : η^4 ≤ b^4 := by
    simpa only [← pow_mul] using (sq_le_sq₀ (sq_nonneg η) (sq_nonneg b)).mpr hs
  have hD : P + 2 * K * b^2 ≤ D * b^4 := by
    calc
      _ = P / η^4 * η^4 + 2 * K / η^2 * (η^2 * b^2) := by
        rw [div_mul_cancel₀ _ (by positivity), ← mul_assoc (_ / _) _ _,
          div_mul_cancel₀ _ (by positivity)]
      _ ≤ P / η^4 * b^4 + 2 * K / η^2 * (b^2 * b^2) :=
        add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
            (by positivity))
      _ = D * b^4 := by unfold D; ring
  unfold P at hD
  linarith only [hc, (abs_le.mp hab).1, (abs_le.mp hBb).1, hD]

/-- The linear and centered quadratic terms integrate to zero. Only
finiteness of the fourth moment is needed. -/
private theorem gaussianPolynomial (C A B D : ℝ) :
    let q := fun z : ℝ => C + A*z + B*(z^2-1) + D*z^4
    Integrable q (gaussianReal 0 1) ∧
    (∫ z, q z ∂gaussianReal 0 1) = C + D * ∫ z : ℝ, z^4 ∂gaussianReal 0 1 := by
  intro q
  have hi : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := IsGaussian.integrable_id
  have hi2 : Integrable (fun z : ℝ => z^2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have hi4 : Integrable (fun z : ℝ => z^4) (gaussianReal 0 1) := by
    have hm : MemLp id (↑(4 : ℕ) : ℝ≥0∞) (gaussianReal 0 1) :=
      memLp_id_gaussianReal' _ (by simp)
    simpa only [id_eq, Real.norm_eq_abs, (show Even 4 by decide).pow_abs] using
      hm.integrable_norm_pow'
  have he2 : (∫ z : ℝ, z^2 ∂gaussianReal 0 1) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using hv
  have ht : Integrable (fun z : ℝ => z^2 - 1) (gaussianReal 0 1) :=
    hi2.sub (integrable_const 1)
  have hu : Integrable (fun z : ℝ => C + A*z) (gaussianReal 0 1) :=
    (integrable_const C).add (hi.const_mul A)
  have hv : Integrable (fun z : ℝ => C + A*z + B*(z^2-1)) (gaussianReal 0 1) :=
    hu.add (ht.const_mul B)
  refine ⟨hv.add (hi4.const_mul D), ?_⟩
  unfold q
  rw [integral_add hv (hi4.const_mul D), integral_add hu (ht.const_mul B),
    integral_add (integrable_const C) (hi.const_mul A),
    integral_const_mul A, integral_const_mul B, integral_const_mul D,
    integral_sub hi2 (integrable_const 1), he2, integral_id_gaussianReal]
  simp

/-- A local upper expansion suffices for the one-step Gaussian average.
The cutoff for the step size is independent of p and its coefficients. -/
theorem gaussianLocalUpper {β η K δ : ℝ} (hβ : 0 < β) (hη : 0 < η) (hK : 0 ≤ K)
    (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (p : ℝ → ℝ) (c A B : ℝ),
      Integrable p (gaussianReal 0 1) → (∀ z, p z ≤ 1) → -1 ≤ c →
      |A| ≤ K → |B| ≤ K →
      (∀ z, let b := β * Real.sqrt h * z
            |b| ≤ η → p z ≤ c + A*b + B*(b^2 - β^2*h) +
              δ / (2 * (1 + β^2)) * (h + b^2)) →
      (∫ z, p z ∂gaussianReal 0 1) ≤ c + δ*h := by
  obtain ⟨D, hD, htail⟩ := quarticOutside (β := β) hη hK
  let m := ∫ z : ℝ, z^4 ∂gaussianReal 0 1
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, D * β^4 * m * h < δ / 2 := by
    have hf : Continuous (fun h : ℝ => D * β^4 * m * h) := continuous_const.mul continuous_id
    exact mem_nhdsWithin_of_mem_nhds ((hf.tendsto 0).eventually
      (eventually_lt_nhds (show D * β^4 * m * 0 < δ / 2 by rw [mul_zero]; positivity)))
  have hbound : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 :=
    mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hsmall, hbound] with h hh hsm h1
  change 0 < h at hh
  intro p c A B hp hp1 hc hA hB hloc
  let e := δ / (2 * (1 + β^2))
  have he : 0 ≤ e := by unfold e; positivity
  have heq : e * (h + β^2*h) = δ*h/2 := by
    unfold e
    field_simp
  obtain ⟨hi, hint⟩ := gaussianPolynomial (c + δ*h/2) (A * (β * Real.sqrt h))
    ((B + e) * (β^2*h)) (D * β^4 * h^2)
  refine (integral_mono hp hi ?_).trans (hint.trans_le ?_)
  · intro z
    let b := β * Real.sqrt h * z
    have h2 : b^2 = β^2*h*z^2 := by
      unfold b
      rw [mul_pow, mul_pow, Real.sq_sqrt hh.le]
    have h4 : b^4 = β^4*h^2*z^4 := by
      rw [show b^4 = (b^2)^2 by ring, h2]
      ring
    have hpoint : p z ≤ c + A*b + B*(b^2 - β^2*h) + e * (h + b^2) + D*b^4 := by
      rcases le_total |b| η with hle | hge
      · exact le_add_of_le_of_nonneg (hloc z hle) (by positivity)
      · have ht := htail h c A B b hh h1.le hc hA hB hge
        have hnn : 0 ≤ e * (h + b^2) := by positivity
        linarith only [hp1 z, ht, hnn]
    refine hpoint.trans_eq ?_
    change _ = c + δ*h/2 + A * (β * Real.sqrt h) * z +
      (B + e) * (β^2*h) * (z^2 - 1) + D * β^4 * h^2 * z^4
    rw [h4, h2, ← heq]
    unfold b
    ring
  · change c + δ*h/2 + D * β^4 * h^2 * m ≤ c + δ*h
    linarith only [mul_le_mul_of_nonneg_right hsm.le hh.le]

end BCF
end
end

/- BcfLifetime.Euler -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

theorem heatComparison (hN : 2 ≤ N) {β d L τ δ η : ℝ} (hβ : 0 < β) (hd : 0 < d)
    (hτ : 0 < τ) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r ∈ Icc d L, ∀ t ∈ Icc τ L,
      ∀ p : ℝ → ℝ, Integrable p (gaussianReal 0 1) → (∀ z, p z ∈ Icc (0:ℝ) 1) →
      ∀ c : ℝ, 0 ≤ c →
      let b := fun z : ℝ => β * Real.sqrt h * z
      let y := fun z : ℝ => r - b z - ((N:ℝ)-1) / r * h
      ((∀ z, |b z| ≤ η → 0 < y z → p z ≤ heatTail N β (y z) t + c) →
        (∫ z, p z ∂gaussianReal 0 1) ≤ heatTail N β r (t+h) + c + δ*h) ∧
      (∀ a ∈ Icc (0:ℝ) 1,
        (∀ z, |b z| ≤ η → 0 < y z → heatTail N β (y z) t - c + a * b z ≤ p z) →
        heatTail N β r (t+h) - c - δ*h ≤ ∫ z, p z ∂gaussianReal 0 1) := by
  let ε := δ / (2 * (1 + β^2))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨q,hq,happ⟩ := heatTaylor (L := L) hN hβ hd hτ hε
  let K := Icc d L ×ˢ Icc τ L
  let f := fun z : ℝ × ℝ => |heatTailR N β z.1 z.2| + |heatTailRR N β z.1 z.2 / 2| + 1
  have hf : ContinuousOn f K := by
    intro z hz
    have hr := hd.trans_le hz.1.1
    have ht := hτ.trans_le hz.2.1
    exact (((heatTailR_continuousAt N hβ hr ht).abs.add
      (((heatTailRR_continuousAt N hβ hr ht).div_const 2).abs)).add
        continuousAt_const).continuousWithinAt
  obtain ⟨B,hB⟩ := (show IsCompact K from isCompact_Icc.prod isCompact_Icc).bddAbove_image hf
  have hg := gaussianLocalUpper hβ (lt_min hq hη) (le_max_left 0 B) hδ
  filter_upwards [hg, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hq)]
    with h hgh hh0 hq'
  intro r hr t ht p hp hp1 c hc
  have h1 : |heatTailR N β r t| + |heatTailRR N β r t / 2| + 1 ≤ max 0 B :=
    le_trans (hB (show f (r,t) ∈ f '' K from ⟨(r,t),⟨hr,ht⟩,rfl⟩)) (le_max_right _ _)
  have h2 : |heatTailRR N β r t / 2| ≤ max 0 B := by linarith [abs_nonneg (heatTailR N β r t)]
  have h3 : |heatTailR N β r t| + 1 ≤ max 0 B := by linarith [abs_nonneg (heatTailRR N β r t / 2)]
  have hh : h ∈ Ioc (0:ℝ) q := ⟨hh0,le_of_lt hq'⟩
  dsimp only
  constructor
  · intro hup
    refine hgh p (heatTail N β r (t+h) + c) (-heatTailR N β r t)
      (heatTailRR N β r t / 2) hp (fun z => (hp1 z).2)
      (by linarith [heatTail_nonneg hN β r (t+h)]) (by rw [abs_neg]; linarith) h2 ?_
    intro z
    dsimp only
    intro hz
    obtain ⟨hy,ha⟩ := happ r hr t ht h hh _ (le_min_iff.mp hz).1
    have h := hup z (le_min_iff.mp hz).2 hy
    linarith only [h, (abs_le.mp ha).2]
  · intro a ha hlo
    have hA : |heatTailR N β r t - a| ≤ max 0 B := by
      exact (abs_sub _ _).trans ((add_le_add le_rfl (show |a| ≤ 1 by
        rw [abs_of_nonneg ha.1]; exact ha.2)).trans h3)
    have hmain := hgh (fun z => -p z) (-heatTail N β r (t+h) + c)
      (heatTailR N β r t - a) (-(heatTailRR N β r t / 2)) hp.neg
      (fun z => by linarith [(hp1 z).1]) (by linarith [heatTail_le_one hN β r (t+h)])
      hA (by rwa [abs_neg])
    rw [integral_neg] at hmain
    suffices -(∫ z, p z ∂gaussianReal 0 1) ≤ -heatTail N β r (t+h) + c + δ*h by linarith
    apply hmain
    intro z
    dsimp only
    intro hz
    obtain ⟨hy,htay⟩ := happ r hr t ht h hh _ (le_min_iff.mp hz).1
    have hi := hlo z (le_min_iff.mp hz).2 hy
    linarith only [hi, (abs_le.mp htay).1]

end BCF
end
end

/- BcfLifetime.Markov -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF

private theorem measurableRadiusStep {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (h : ℝ)
    {r b : Ω → ℝ} (hr : Measurable r) (hb : Measurable b) :
    Measurable (fun ω => radiusUpdate n h (r ω) (b ω)) := by
  unfold radiusUpdate
  refine Measurable.ite ?_ ?_ measurable_const
  · rw [Set.ofPred_and]
    exact (measurableSet_lt measurable_const hr).inter
      (measurableSet_le measurable_const (hr.sub hb))
  · exact ((hr.sub hb).add (((hr.sub hb).pow_const 2).sub measurable_const).sqrt).div_const _

private theorem walkChanceStep (n : ℕ) (β h : ℝ) (j : ℕ) (r : ℝ) :
    walkChance n β h (j+1) r =
      ∫ z : ℝ, walkChance n β h j (radiusUpdate n h r (β * Real.sqrt h * z)) ∂gaussianReal 0 1 :=
  rfl

theorem walkChance_mem_Icc (n : ℕ) (β h : ℝ) (j : ℕ) (r : ℝ) :
    walkChance n β h j r ∈ Icc (0 : ℝ) 1 := by
  induction j generalizing r with
  | zero =>
    change (if 0 < r then (1 : ℝ) else 0) ∈ Icc 0 1
    split <;> simp
  | succ j ih =>
    rw [walkChanceStep]
    refine ⟨integral_nonneg (fun z => (ih _).1), ?_⟩
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => (ih _).1)
      (integrable_const (1 : ℝ)) (Eventually.of_forall fun z => (ih _).2)) ?_
    simp

theorem measurable_walkChance (n : ℕ) (β h : ℝ) (j : ℕ) :
    Measurable (walkChance n β h j) := by
  induction j with
  | zero =>
    change Measurable (fun r : ℝ => if 0 < r then (1 : ℝ) else 0)
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const
  | succ j ih =>
    have hm : Measurable (fun p : ℝ × ℝ =>
        walkChance n β h j (radiusUpdate n h p.1 (β * Real.sqrt h * p.2))) :=
      ih.comp (measurableRadiusStep n h measurable_fst (measurable_snd.const_mul _))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 1)).measurable

theorem integrable_walkChance_update (n : ℕ) (β h : ℝ) (j : ℕ) (r : ℝ) :
    Integrable (fun z : ℝ => walkChance n β h j
      (radiusUpdate n h r (β * Real.sqrt h * z))) (gaussianReal 0 1) := by
  refine (integrable_const (1 : ℝ)).mono_nonneg ?_
    (Eventually.of_forall fun _ => (walkChance_mem_Icc n β h j _).1)
    (Eventually.of_forall fun _ => (walkChance_mem_Icc n β h j _).2)
  exact ((measurable_walkChance n β h j).comp
    (measurableRadiusStep n h measurable_const (measurable_id.const_mul _))).aestronglyMeasurable

private theorem radiusWalkStep (n : ℕ) (h : ℝ) (w : Signal) (r : ℝ) (j : ℕ) :
    radiusWalk n h w r (j+1) = radiusUpdate n h (radiusWalk n h w r j)
      (w (((j:ℝ)+1)*h).toNNReal - w ((j:ℝ)*h).toNNReal) :=
  rfl

private theorem measurableWalk {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (β h : ℝ) (j : ℕ)
    {w : Ω → PathSpace} {r : Ω → ℝ} (hw : Measurable w) (hr : Measurable r) :
    Measurable (fun ω => radiusWalk n h (β • w ω) (r ω) j) := by
  induction j with
  | zero => exact hr
  | succ j ih =>
    have he (t : ℝ≥0) : Measurable (fun ω => β * w ω t) :=
      ((ContinuousMap.measurable_eval t).comp hw).const_mul _
    exact measurableRadiusStep n h ih ((he _).sub (he _))

theorem measurableSet_radiusWalk_pos (n : ℕ) (β h : ℝ) (j : ℕ) (r : ℝ) :
    MeasurableSet {w : PathSpace | 0 < radiusWalk n h (β • w) r j} :=
  measurableSet_lt measurable_const (measurableWalk n β h j measurable_id measurable_const)

/-- Remove the first step of the radius chain and translate the grid by h. -/
private theorem radiusWalkSplit (n : ℕ) (β : ℝ) {h : ℝ} (hh : 0 < h) (j : ℕ) (r : ℝ)
    (w : PathSpace) (hw : w 0 = 0) :
    radiusWalk n h (β • w) r (j+1) =
      radiusWalk n h (β • futurePath h.toNNReal w) (radiusUpdate n h r (β * w h.toNNReal)) j := by
  induction j with
  | zero =>
    rw [radiusWalkStep]
    change radiusUpdate n h r (β * w _ - β * w _) = radiusUpdate n h r (β * w h.toNNReal)
    simp [hw]
  | succ j ih =>
    have htime (x : ℝ) (hx : 0 ≤ x) :
        h.toNNReal + (x * h).toNNReal = ((x + 1) * h).toNNReal := by
      rw [← Real.toNNReal_add hh.le (mul_nonneg hx hh.le), add_mul, one_mul, add_comm]
    rw [radiusWalkStep, ih, radiusWalkStep n h _ _ j]
    apply congrArg (radiusUpdate n h _)
    change β * w _ - β * w _ =
      β * (w (h.toNNReal + _) - w h.toNNReal) - β * (w (h.toNNReal + _) - w h.toNNReal)
    rw [Nat.cast_succ, htime ((j : ℝ) + 1) (by positivity), htime (j : ℝ) (by positivity)]
    ring

/-- Under Wiener measure the normalized first grid value and the translated
future path have the product of the standard normal and Wiener laws. -/
private theorem firstStepLaw {h : ℝ} (hh : 0 < h) :
    HasLaw (fun w : PathSpace => (w h.toNNReal / Real.sqrt h, futurePath h.toNNReal w))
      ((gaussianReal 0 1).prod wienerMeasure) wienerMeasure := by
  let Z (w : PathSpace) := w h.toNNReal / Real.sqrt h
  have hm : Measurable Z := (ContinuousMap.measurable_eval h.toNNReal).div_const _
  have hf := measurable_futurePath h.toNNReal
  have hv : h.toNNReal / NNReal.mk (Real.sqrt h ^ 2) (sq_nonneg _) = (1 : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_one, Real.coe_toNNReal _ hh.le,
      Real.sq_sqrt hh.le, div_self hh.ne']
  have hz : HasLaw Z (gaussianReal 0 1) wienerMeasure := by
    convert! gaussianReal_div_const (hasLaw_eval_wienerMeasure h.toNNReal) (Real.sqrt h) using 1
    exact congrArg₂ gaussianReal (zero_div _).symm hv.symm
  have hi : IndepFun Z (futurePath h.toNNReal) wienerMeasure := by
    simpa only [Function.comp_def, id_eq, Z, pastPath, ContinuousMap.coe_mk, min_self] using
      (indepFun_pastPath_futurePath h.toNNReal).comp hm measurable_id
  refine ⟨(hm.prodMk hf).aemeasurable, ?_⟩
  exact (hi.map_prod_eq_prod_map_map hm.aemeasurable hf.aemeasurable).trans
    (by rw [hz.map_eq, map_futurePath])

/-- Survival at a fixed grid index is obtained by iterating the Gaussian
transition on the initial radius, with the zero radius absorbing. -/
theorem wienerMeasure_radiusWalk_pos (n : ℕ) (β : ℝ) {h : ℝ} (hh : 0 < h) (j : ℕ) (r : ℝ) :
    wienerMeasure.real {w : PathSpace | 0 < radiusWalk n h (β • w) r j} =
      walkChance n β h j r := by
  induction j generalizing r with
  | zero =>
    change wienerMeasure.real {w : PathSpace | 0 < r} = if 0 < r then 1 else 0
    by_cases hr : 0 < r <;> simp [hr]
  | succ j ih =>
    let R (z : ℝ) := radiusUpdate n h r (β * Real.sqrt h * z)
    let S := {p : ℝ × PathSpace | 0 < radiusWalk n h (β • p.2) (R p.1) j}
    have hR : Measurable R := measurableRadiusStep n h measurable_const (measurable_id.const_mul _)
    have hS : MeasurableSet S := measurableSet_lt measurable_const
      (measurableWalk n β h j measurable_snd (hR.comp measurable_fst))
    have heq : {w : PathSpace | 0 < radiusWalk n h (β • w) r (j+1)} =ᵐ[wienerMeasure]
        {w : PathSpace | (w h.toNNReal / Real.sqrt h, futurePath h.toNNReal w) ∈ S} := by
      filter_upwards [ae_eval_zero_wienerMeasure] with w hw
      have he : R (w h.toNNReal / Real.sqrt h) = radiusUpdate n h r (β * w h.toNNReal) := by
        unfold R
        rw [mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hh).ne']
      simp only [S, mem_ofPred_eq, radiusWalkSplit n β hh j r w hw, he]
    rw [walkChanceStep, measureReal_congr heq, (firstStepLaw hh).measureReal_eq
      (p := fun p => p ∈ S) hS]
    change ((gaussianReal 0 1).prod wienerMeasure).real S = _
    rw [← integral_indicator_one hS,
      integral_prod (S.indicator 1) ((integrable_const (1 : ℝ)).indicator hS)]
    apply integral_congr_ae
    filter_upwards with z
    have hm : MeasurableSet (Prod.mk z ⁻¹' S) := (measurable_const.prodMk measurable_id) hS
    have hslice : (fun w => S.indicator (1 : ℝ × PathSpace → ℝ) (z,w)) =
        (Prod.mk z ⁻¹' S).indicator 1 := by ext w; rfl
    rw [hslice, integral_indicator_one hm]
    exact ih (R z)

end BCF
end
end

/- BcfLifetime.Bounds -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

private theorem killedChance (n : ℕ) (β h : ℝ) (j : ℕ) :
    walkChance n β h j 0 = 0 := by
  induction j with
  | zero => simp [walkChance]
  | succ j ih =>
    change (∫ z : ℝ, walkChance n β h j (radiusUpdate n h 0 (β * Real.sqrt h * z))
      ∂gaussianReal 0 1) = 0
    simp [radiusUpdate, ih]

theorem chanceBounds (hN : 2 ≤ N) {β t r : ℝ} (hβ : 0 < β) (ht : 0 < t) (hr : 0 < r)
    {e τ L δ : ℝ} (he : 0 < e) (hτ : 0 < τ) (hL : 1 ≤ L) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      let p := walkChance N β (t / ((n:ℝ)+1)) (n+1) r
      (2*e ≤ r → heatTail N β (r-e) (t+τ) - heatTail N β e τ - r/L - δ*t ≤ p) ∧
      p ≤ heatTail N β (r+e) (t+τ) + (1 - heatTail N β e τ) +
        (1 - heatTail N β L (t+τ)) + δ*t := by
  let M := L + e + t + τ
  have hc := heatComparison (L := M) hN hβ he hτ hδ (half_pos he)
  let H := fun n : ℕ => t / ((n:ℝ)+1)
  have hH (n : ℕ) : 0 < H n := by unfold H; positivity
  have hh : Tendsto H atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hH⟩
    exact (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_div_atTop t
  have ha : Tendsto (fun n => criticalSize N (H n)) atTop (𝓝 0) := by
    simpa [criticalSize] using
      ((tendsto_const_nhds (x := (N:ℝ)+1)).mul (tendsto_nhds_of_tendsto_nhdsWithin hh)).sqrt
  filter_upwards [hh.eventually hc,ha.eventually (gt_mem_nhds (half_pos he))] with n hc' ha'
  let h := H n
  have hh0 : 0 < h := hH n
  have hcrit : criticalSize N h ≤ e/2 := le_of_lt ha'
  have hL0 : 0 < L := by linarith
  let A := heatTail N β e τ
  let B := (1 - A) + (1 - heatTail N β L (t+τ))
  have hA : 0 ≤ A := heatTail_nonneg hN β e τ
  have hA1 : A ≤ 1 := heatTail_le_one hN β e τ
  have hB : 0 ≤ B := by unfold B; linarith [heatTail_le_one hN β L (t+τ)]
  have step (j : ℕ) (hj : (j:ℝ)*h ≤ t) (x : ℝ) (hx : 0 < x) :
      (e ≤ x → heatTail N β (x-e) ((j:ℝ)*h+τ) - A - x/L - δ*((j:ℝ)*h) ≤
        walkChance N β h j x) ∧
      walkChance N β h j x ≤ heatTail N β (x+e) ((j:ℝ)*h+τ) + B + δ*((j:ℝ)*h) := by
    induction j generalizing x with
    | zero =>
      have hw : walkChance N β h 0 x = 1 := by simp [walkChance,hx]
      simp only [hw, Nat.cast_zero, zero_mul, zero_add, mul_zero, sub_zero, add_zero]
      constructor
      · intro _
        linarith [heatTail_le_one hN β (x-e) τ, div_nonneg hx.le hL0.le]
      · have hb := heatTail_mono_radius hN β hτ he.le (le_add_of_nonneg_left hx.le)
        unfold B A
        linarith [heatTail_le_one hN β L (t+τ)]
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul] at hj ⊢
      let s := (j:ℝ)*h + τ
      have hs : τ ≤ s := le_add_of_nonneg_left (by positivity)
      have hs0 := hτ.trans_le hs
      have hjs : (j:ℝ)*h ≤ t := by linarith
      have hsM : s ∈ Icc τ M := ⟨hs,by unfold s M; linarith⟩
      have hδj : 0 ≤ δ*((j:ℝ)*h) := by positivity
      have hδs : 0 ≤ δ*((j:ℝ)*h+h) := by positivity
      have hs' : (j:ℝ)*h+h+τ = s+h := by unfold s; ring
      rw [hs']
      let b := fun z : ℝ => β * Real.sqrt h * z
      let u := fun z => radiusUpdate N h x (b z)
      let p := fun z => walkChance N β h j (u z)
      have hp : Integrable p (gaussianReal 0 1) := integrable_walkChance_update N β h j x
      have hp1 : ∀ z, p z ∈ Icc (0:ℝ) 1 := fun z => walkChance_mem_Icc N β h j (u z)
      have hp' : walkChance N β h (j+1) x = ∫ z, p z ∂gaussianReal 0 1 := rfl
      obtain ⟨hnn,hone⟩ := walkChance_mem_Icc N β h (j+1) x
      constructor
      · intro hex
        by_cases hsmall : x ≤ 2*e
        · have hsA : heatTail N β (x-e) (s+h) ≤ A :=
            (heatTail_anti_time hN hβ (x-e) hτ (by linarith : τ ≤ s+h)).trans
            (heatTail_mono_radius hN β hτ (sub_nonneg.mpr hex) (by linarith))
          linarith [div_nonneg hx.le hL0.le]
        by_cases hbig : L ≤ x
        · linarith [heatTail_le_one hN β (x-e) (s+h), (one_le_div hL0).mpr hbig]
        have hrM : x-e ∈ Icc e M := ⟨by linarith, by unfold M; linarith⟩
        have hK : 0 ≤ A + x/L + δ*((j:ℝ)*h) := by positivity
        have haL : 1/L ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hL0).mpr hL⟩
        have hlow := (hc' (x-e) hrM s hsM p hp hp1 _ hK).2 (1/L) haL
        have hlow' : heatTail N β (x-e) (s+h) - (A+x/L+δ*((j:ℝ)*h)) - δ*h ≤
            ∫ z, p z ∂gaussianReal 0 1 := by
          apply hlow
          intro z hb hy
          obtain ⟨huz,hu1,hu2⟩ := (radiusShift hN hh0 he hcrit x (b z) hb).2 (by linarith)
          have hu3 : e ≤ u z := by change _ ≤ radiusUpdate _ _ _ _; linarith only [hu1,hy]
          have hi := (ih hjs (u z) huz).1 hu3
          have hm := heatTail_mono_radius hN β hs0 hy.le hu1
          have hbnd := div_le_div_of_nonneg_right hu2 hL0.le
          change _ ≤ p z
          change heatTail N β (u z-e) s - A - u z/L - δ*((j:ℝ)*h) ≤ p z at hi
          change u z/L ≤ (x-b z)/L at hbnd
          rw [sub_div] at hbnd
          rw [show (1:ℝ)/L * b z = b z/L by ring]
          linarith only [hi, hm, hbnd]
        rw [hp']
        linarith only [hlow']
      · by_cases hbig : L ≤ x
        · have hLg : heatTail N β L (t+τ) ≤ heatTail N β (x+e) (s+h) :=
            (heatTail_anti_time hN hβ L (add_pos hs0 hh0)
              (by unfold s; linarith : s+h ≤ t+τ)).trans
              (heatTail_mono_radius hN β (add_pos hs0 hh0) hL0.le (by linarith))
          unfold B
          linarith
        have hrM : x+e ∈ Icc e M := ⟨by linarith,by unfold M; linarith⟩
        have hK : 0 ≤ B + δ*((j:ℝ)*h) := add_nonneg hB hδj
        have hup := (hc' (x+e) hrM s hsM p hp hp1 _ hK).1
        have hup' : (∫ z, p z ∂gaussianReal 0 1) ≤
            heatTail N β (x+e) (s+h) + (B+δ*((j:ℝ)*h)) + δ*h := by
          apply hup
          intro z hb hy
          by_cases huz : 0 < u z
          · have hu1 := (radiusShift hN hh0 he hcrit x (b z) hb).1 huz
            have hi := (ih hjs (u z) huz).2
            have hm := heatTail_mono_radius hN β hs0 (add_pos huz he).le hu1
            exact hi.trans ((add_le_add_left (add_le_add_left hm B) _).trans_eq (add_assoc _ _ _))
          · have hu0 := le_antisymm (le_of_not_gt huz) (radiusUpdateData hN hh0 x (b z)).1
            change walkChance N β h j (u z) ≤ _
            rw [hu0,killedChance]
            exact add_nonneg (heatTail_nonneg hN _ _ _) hK
        rw [hp']
        linarith only [hup']
  have ht' : ((↑(n+1 : ℕ) : ℝ)*h) = t := by
    unfold h H
    rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity)]
  have hi := step (n+1) ht'.le r hr
  rw [ht'] at hi
  refine ⟨fun h2 => hi.1 (by linarith), ?_⟩
  have hh' := hi.2
  unfold B A at hh'
  rw [← add_assoc (heatTail N β (r+e) (t+τ))] at hh'
  exact hh'

end BCF
end
end

/- BcfLifetime.Limit -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

private lemma alongHeatTail (hN : 2 ≤ N) {β t r : ℝ} (hβ : 0 < β) (ht : 0 < t)
    {f g : ℝ → ℝ} (hf : Tendsto f (𝓝 0) (𝓝 r)) (hg : Tendsto g (𝓝 0) (𝓝 t)) :
    Tendsto (fun u => heatTail N β (f u) (g u)) (𝓝 0) (𝓝 (heatTail N β r t)) := by
  have hh := (heatTail_continuousAt hN hβ r ht).tendsto.comp (hf.prodMk_nhds hg)
  simpa only [Function.comp_def] using hh

private lemma shiftedTime (hN : 2 ≤ N) {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (r : ℝ) :
    Tendsto (fun u => heatTail N β r (t+u)) (𝓝 0) (𝓝 (heatTail N β r t)) := by
  have hs : Tendsto (fun u : ℝ => t + u) (𝓝 0) (𝓝 t) := by
    simpa only [id_eq, add_zero] using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add t
  exact alongHeatTail hN hβ ht (tendsto_const_nhds (x := r)) hs

private lemma lowerChoice (hN : 2 ≤ N) {β t r a : ℝ} (hβ : 0 < β) (ht : 0 < t)
    (hr : 0 < r) (ha : a < heatTail N β r t) :
    ∃ e τ L δ : ℝ, 0 < e ∧ 0 < τ ∧ 1 ≤ L ∧ 0 < δ ∧ 2*e ≤ r ∧
      a < heatTail N β (r-e) (t+τ) - heatTail N β e τ - r/L - δ*t := by
  obtain ⟨τ,hτ,ha₁⟩ := ((shiftedTime hN hβ ht r).eventually_const_lt ha).exists_gt
  have hsub : Tendsto (fun e : ℝ => r-e) (𝓝 0) (𝓝 r) := by
    simpa only [id_eq, sub_zero] using (tendsto_id (x := 𝓝 (0 : ℝ))).const_sub r
  have h₁ : Tendsto (fun e => heatTail N β (r-e) (t+τ)) (𝓝 0)
      (𝓝 (heatTail N β r (t+τ))) :=
    alongHeatTail hN hβ (add_pos ht hτ) hsub tendsto_const_nhds
  have h₂ : Tendsto (fun e => heatTail N β e τ) (𝓝 0) (𝓝 0) := by
    have hz : Tendsto (fun e => heatTail N β e τ) (𝓝 0) (𝓝 (heatTail N β 0 τ)) :=
      alongHeatTail hN hβ hτ (f := fun x => x) tendsto_id tendsto_const_nhds
    rwa [heatTail_zero hN] at hz
  obtain ⟨e,he,her,ha₂⟩ := ((eventually_lt_nhds (half_pos hr)).and
    ((h₁.sub h₂).eventually_const_lt (u := a) (by simpa only [sub_zero] using ha₁))).exists_gt
  have h₃ := (tendsto_id (x := (atTop : Filter ℝ))).const_div_atTop r
  obtain ⟨L,hL,ha₃⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((h₃.const_sub (heatTail N β (r-e) (t+τ) - heatTail N β e τ)).eventually_const_lt (u := a)
      (by simpa only [sub_zero] using ha₂))).exists
  have h₄ := ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const t).const_sub
    (heatTail N β (r-e) (t+τ) - heatTail N β e τ - r/L)
  obtain ⟨δ,hδ,ha₄⟩ := (h₄.eventually_const_lt (u := a)
    (by simpa only [id_eq, zero_mul, sub_zero] using ha₃)).exists_gt
  exact ⟨e,τ,L,δ,he,hτ,hL,hδ,by linarith,ha₄⟩

private lemma upperChoice (hN : 2 ≤ N) {β t r a : ℝ} (hβ : 0 < β) (ht : 0 < t)
    (ha : heatTail N β r t < a) :
    ∃ e τ L δ : ℝ, 0 < e ∧ 0 < τ ∧ 1 ≤ L ∧ 0 < δ ∧
      heatTail N β (r+e) (t+τ) + (1 - heatTail N β e τ) +
        (1 - heatTail N β L (t+τ)) + δ*t < a := by
  have hadd : Tendsto (fun e : ℝ => r+e) (𝓝 0) (𝓝 r) := by
    simpa only [id_eq, add_zero] using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add r
  have h₁ : Tendsto (fun e => heatTail N β (r+e) t) (𝓝 0) (𝓝 (heatTail N β r t)) :=
    alongHeatTail hN hβ ht hadd tendsto_const_nhds
  obtain ⟨e,he,ha₁⟩ := (h₁.eventually_lt_const ha).exists_gt
  have h₂ := ((shiftedTime hN hβ ht (r+e)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).add
      ((heatTail_tendsto_zero_time hN hβ he).const_sub 1)
  obtain ⟨τ,hτ,ha₂⟩ := (eventually_mem_nhdsWithin.and (h₂.eventually_lt_const (u := a)
    (by simpa only [sub_self, add_zero] using ha₁))).exists
  change 0 < τ at hτ
  have h₃ := ((heatTail_tendsto_infty_radius hN hβ (add_pos ht hτ)).const_sub 1).const_add
    (heatTail N β (r+e) (t+τ) + (1 - heatTail N β e τ))
  obtain ⟨L,hL,ha₃⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (h₃.eventually_lt_const (u := a) (by simpa only [sub_self, add_zero] using ha₂))).exists
  have h₄ := ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const t).const_add
    (heatTail N β (r+e) (t+τ) + (1 - heatTail N β e τ) +
      (1 - heatTail N β L (t+τ)))
  obtain ⟨δ,hδ,ha₄⟩ := (h₄.eventually_lt_const (u := a)
    (by simpa only [zero_mul, add_zero] using ha₃)).exists_gt
  exact ⟨e,τ,L,δ,he,hτ,hL,hδ,ha₄⟩

theorem chanceLimit (hN : 2 ≤ N) {β t r : ℝ} (hβ : 0 < β) (ht : 0 < t) (hr : 0 < r) :
    Tendsto (fun n : ℕ => walkChance N β (t / ((n:ℝ)+1)) (n+1) r) atTop
      (𝓝 (heatTail N β r t)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨e,τ,L,δ,he,hτ,hL,hδ,her,hlo⟩ := lowerChoice hN hβ ht hr ha
    filter_upwards [chanceBounds hN hβ ht hr he hτ hL hδ] with n hn
    exact hlo.trans_le (hn.1 her)
  · intro a ha
    obtain ⟨e,τ,L,δ,he,hτ,hL,hδ,hhi⟩ := upperChoice hN hβ ht ha
    filter_upwards [chanceBounds hN hβ ht hr he hτ hL hδ] with n hn
    exact hn.2.trans_lt hhi

end BCF
end
end

/- BcfLifetime.Radial -/
section
open Filter MeasureTheory Set
open scoped NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

private def radialValue (ρ : Field N) (a k : ℝ) : Field N :=
  fun y => max (ρ y) a + k / max (ρ y) a

private def radialFactor (a r : ℝ) : ℝ :=
  if r ≤ a then (2 * a - r) / a ^ 2 else r⁻¹

private def radialFlux (ρ : Field N) (a : ℝ) (y : X N) : X N :=
  radialFactor a (ρ y) • y

-- Above the cutoff the divided differences of the profile lie in [0,1].
private theorem radialValue_lip {ρ : Field N} (hρ : NormData ρ) {a k : ℝ}
    (ha : 0 < a) (hk : 0 ≤ k) (hle : k ≤ a ^ 2) : Lip (radialValue ρ a k) := by
  apply hρ.lip_of_bound (K := 1) zero_le_one
  intro x y
  rw [one_mul]
  let u := max (ρ x) a
  let v := max (ρ y) a
  have hu : 0 < u := ha.trans_le (le_max_right _ _)
  have hv : 0 < v := ha.trans_le (le_max_right _ _)
  have huv : k ≤ u * v := by
    refine hle.trans ?_
    rw [sq]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) ha.le hu.le
  have hu₁ : 0 ≤ 1 - k / (u * v) :=
    sub_nonneg.mpr ((div_le_one (mul_pos hu hv)).mpr huv)
  have hu₂ : 1 - k / (u * v) ≤ 1 :=
    sub_le_self _ (div_nonneg hk (mul_pos hu hv).le)
  calc
    |radialValue ρ a k x - radialValue ρ a k y| =
        |(u - v) * (1 - k / (u * v))| := by
      change |u + k / u - (v + k / v)| = _
      congr 1
      field_simp
      ring
    _ ≤ |u - v| := by
      rw [abs_mul, abs_of_nonneg hu₁]
      exact mul_le_of_le_one_right (abs_nonneg _) hu₂
    _ ≤ |ρ x - ρ y| := abs_max_sub_max_le_abs _ _ _
    _ ≤ ρ (x - y) := hρ.diff_bound _ _

-- The two branches fit together as a smooth function of two Lipschitz maps.
private theorem radialFlux_lip {ρ : Field N} (hρ : NormData ρ) {a : ℝ}
    (ha : 0 < a) : LocallyLipschitz (radialFlux ρ a) := by
  obtain ⟨_, hL⟩ := hρ.lip
  obtain ⟨_, hZ⟩ := wulffField_lip hρ 0 ha
  simp only [sub_zero] at hZ
  let f : ℝ × X N → X N := fun p => (2 - p.1 / a) • p.2
  have hf : ContDiff ℝ 1 f := by
    unfold f
    fun_prop
  have he : radialFlux ρ a =
      f ∘ (fun y => (min (ρ y) a, (max (ρ y) a)⁻¹ • y)) := by
    funext y
    simp only [Function.comp_apply, f, radialFlux, smul_smul]
    suffices radialFactor a (ρ y) = (2 - min (ρ y) a / a) * (max (ρ y) a)⁻¹ by
      rw [this]
    unfold radialFactor
    rcases le_or_gt (ρ y) a with hy | hy
    · rw [ite_eq_left hy, min_eq_left hy, max_eq_right hy]
      field_simp
    · rw [ite_eq_right hy.not_ge, min_eq_right hy.le, max_eq_left hy.le, div_self ha.ne']
      ring
  rw [he]
  exact hf.locallyLipschitz.comp ((hL.min_const a).prodMk hZ).locallyLipschitz

private theorem radialFlux_calibration {φ : Field N} (hφ : NormData φ) {a k : ℝ}
    (ha : 0 < a) (hle : k ≤ a ^ 2) :
    let v := radialValue (polar φ) a k
    let z := radialFlux (polar φ) a
    ∀ᵐ y ∂volume, polar φ (z y) ≤ 1 ∧ ⟪z y, gradient v y⟫_ℝ = φ (gradient v y) := by
  intro v z
  have hρ := hφ.polar_norm
  obtain ⟨_, hL⟩ := hρ.lip
  have hn := wulffSphere_null hφ 0 ha
  have hc := wulffCalibration hφ 0 ha zero_le_one a hρ.lip hn
  let u : Field N := fun y => max (polar φ y) a
  have he : (fun y => a + 1 * max (polar φ (y - 0) - a) 0) = u := by
    funext y
    simp only [u, sub_zero, one_mul]
    rcases le_total (polar φ y) a with hy | hy
    · rw [max_eq_right (sub_nonpos.mpr hy), max_eq_right hy, add_zero]
    · rw [max_eq_left (sub_nonneg.mpr hy), max_eq_left hy]
      ring
  dsimp only at hc
  rw [he] at hc
  simp only [sub_zero] at hc hn
  filter_upwards [hn, hc, (hL.max_const a).ae_differentiableAt (μ := volume)] with y hy hs hd
  rcases hy.lt_or_gt with hin | hout
  · have hloc : v =ᶠ[𝓝 y] fun _ => a + k / a := by
      filter_upwards [(hL.continuous.tendsto y).eventually (eventually_lt_nhds hin)] with w hw
      simp only [v, radialValue, max_eq_right hw.le]
    refine ⟨?_, ?_⟩
    · have hp : 0 ≤ (2 * a - polar φ y) / a ^ 2 :=
        div_nonneg (by linarith) (sq_nonneg _)
      dsimp only [z, radialFlux, radialFactor]
      rw [ite_eq_left hin.le, hρ.2.2.1, abs_of_nonneg hp, div_mul_eq_mul_div,
        div_le_iff₀ (sq_pos_of_pos ha)]
      nlinarith [sq_nonneg (a - polar φ y)]
    · rw [hloc.gradient_eq, gradient_fun_const, inner_zero_right, (hφ.2.1 0).mpr rfl]
  · have hp : 0 < u y := ha.trans_le (le_max_right _ _)
    have hku : k ≤ u y ^ 2 :=
      hle.trans (pow_le_pow_left₀ ha.le (le_max_right _ _) 2)
    have hpos : 0 ≤ 1 - k / u y ^ 2 :=
      sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hp)).mpr hku)
    have hprof : HasDerivAt (fun t : ℝ => t + k / t) (1 - k / u y ^ 2) (u y) := by
      simpa only [id_eq, div_eq_mul_inv, mul_neg, sub_eq_add_neg] using
        (hasDerivAt_id (u y)).fun_add ((hasDerivAt_inv hp.ne').const_mul k)
    have hg : gradient v y = (1 - k / u y ^ 2) • gradient u y :=
      (hprof.comp_hasGradientAt hd.hasGradientAt).gradient
    have hz : z y = (max (polar φ y) a)⁻¹ • y := by
      simp only [z, radialFlux, radialFactor, ite_eq_right hout.not_ge, max_eq_left hout.le]
    rw [hz, hg, real_inner_smul_right, hφ.2.2.1, abs_of_nonneg hpos, hs.2]
    exact ⟨hs.1, rfl⟩

private theorem radialFactor_deriv {a r : ℝ} (ha : 0 < a) (hne : r ≠ a) :
    HasDerivAt (radialFactor a) (-(max r a ^ 2)⁻¹) r := by
  rcases hne.lt_or_gt with hi | ho
  · rw [max_eq_right hi.le, ← one_div, ← neg_div]
    refine (((hasDerivAt_id r).const_sub (2 * a)).div_const (a ^ 2)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hi] with s hs
    exact ite_eq_left hs.le
  · rw [max_eq_left ho.le]
    refine (hasDerivAt_inv (ha.trans ho).ne').congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ho] with s hs
    exact ite_eq_right hs.not_ge

private theorem radialFactor_eq {a h r : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hasq : a ^ 2 = ((N : ℝ) + 1) * h) :
    radialFactor a r * (N : ℝ) + (-(max r a ^ 2)⁻¹) * r =
      (max r a + ((N : ℝ) - 1) * h / max r a - r) / h := by
  unfold radialFactor
  rcases le_or_gt r a with hi | ho
  · rw [ite_eq_left hi, max_eq_right hi]
    field_simp
    linear_combination (r - a) * hasq
  · have hr := ha.trans ho
    rw [ite_eq_right ho.not_ge, max_eq_left ho.le]
    field_simp
    ring

-- Local Lipschitz continuity across the sphere rules out a singular boundary term.
private theorem radialFlux_divergence {φ : Field N} (hφ : NormData φ) {a h : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hasq : a ^ 2 = ((N : ℝ) + 1) * h) :
    let v := radialValue (polar φ) a (((N : ℝ) - 1) * h)
    let z := radialFlux (polar φ) a
    TauCeti.HasWeakDivergenceOn volume ⊤ z (fun y => (v y - polar φ y) / h) := by
  intro v z
  have hρ := hφ.polar_norm
  have hl := radialFlux_lip hρ ha
  have hw : TauCeti.HasWeakFDerivOn volume ⊤ z (fderiv ℝ z) :=
    LocallyLipschitzOn.hasWeakFDerivOn_fderiv hl.locallyLipschitzOn
  refine hw.hasWeakDivergenceOn.congr_ae EventuallyEq.rfl ?_
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  obtain ⟨_, hL⟩ := hρ.lip
  have hn := wulffSphere_null hφ 0 ha
  simp only [sub_zero] at hn
  filter_upwards [hn, hL.ae_differentiableAt (μ := volume)] with y hy hd
  have he : fderiv ℝ (polar φ) y y = polar φ y := by
    apply hd.hasFDerivAt.apply_self_eq_of_eventually_homogeneous
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [hρ.2.2.1, abs_of_pos ht, smul_eq_mul]
  have hc := (radialFactor_deriv ha hy).comp_hasFDerivAt y hd.hasFDerivAt
  refine (TauCeti.trace_fderiv_smul hc.differentiableAt differentiableAt_id).trans ?_
  rw [fderiv_id, ContinuousLinearMap.coe_id, LinearMap.trace_id, finrank_euclideanSpace_fin,
    hc.fderiv]
  change radialFactor a (polar φ y) * (N : ℝ) +
    (-(max (polar φ y) a ^ 2)⁻¹) * fderiv ℝ (polar φ) y y = _
  rw [he]
  exact radialFactor_eq ha hh hasq

/-- The radial resolvent formula, with the value at the interface given by the inner branch. -/
theorem wulffRadialResolvent {φ : Field N} {J : Solver N} {h : ℝ}
    (hN : 2 ≤ N) (hφ : NormData φ) (hj : IsSolver φ J) (h₂ : CMNP.compare φ)
    (hh : 0 < h) (x : X N) :
    let a := Real.sqrt (((N : ℝ) + 1) * h)
    let m := a + ((N : ℝ) - 1) * h / a
    J h (polar φ) x =
      if polar φ x ≤ a then m else polar φ x + ((N : ℝ) - 1) * h / polar φ x := by
  intro a m
  have hp : 0 < ((N : ℝ) + 1) * h := by positivity
  have ha : 0 < a := Real.sqrt_pos_of_pos hp
  have hasq : a ^ 2 = ((N : ℝ) + 1) * h := Real.sq_sqrt hp.le
  let k := ((N : ℝ) - 1) * h
  have hk : 0 ≤ k := by
    have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact mul_nonneg (by linarith) hh.le
  have hle : k ≤ a ^ 2 := by
    rw [hasq]
    exact mul_le_mul_of_nonneg_right (by linarith) hh.le
  let v := radialValue (polar φ) a k
  let z := radialFlux (polar φ) a
  let d : Field N := fun y => (v y - polar φ y) / h
  have hρ := hφ.polar_norm
  have hv : Lip v := radialValue_lip hρ ha hk hle
  have hd : LocalData d := by
    apply Lip.localData
    obtain ⟨K, hV⟩ := hv
    obtain ⟨L, hL⟩ := hρ.lip
    have hD := (lipschitzWith_smul (β := ℝ) h⁻¹).comp (hV.sub hL)
    refine ⟨‖h⁻¹‖₊ * (K + L), ?_⟩
    simpa only [d, Function.comp_def, smul_eq_mul, div_eq_inv_mul] using hD
  have hz : AEMeasurable z volume :=
    (radialFlux_lip hρ ha).continuous.measurable.aemeasurable
  have hs := radialFlux_calibration hφ ha hle
  have hw := radialFlux_divergence hφ ha hh hasq
  have hv' : Resolves φ h (fun y => v y - h * d y) v :=
    resolves_of_flux hφ hv hd hz hs (fun η he hc =>
      hw.integral_inner_gradient_eq_neg_integral_mul ⟨η, he, hc, subset_univ _⟩) h
  have hf : (fun y => v y - h * d y) = polar φ := by
    funext y
    dsimp only [d]
    rw [mul_div_cancel₀ _ hh.ne', sub_sub_cancel]
  rw [hf] at hv'
  rw [(hj h hh _ hρ.lip).unique hv' h₂ hh hρ.lip.localData]
  dsimp only [v, radialValue, k, m]
  rcases le_or_gt (polar φ x) a with hx | hx
  · rw [ite_eq_left hx, max_eq_right hx]
  · rw [ite_eq_right hx.not_ge, max_eq_left hx.le]

end BCF
end
end

/- BcfLifetime.Step -/
section
open Set

noncomputable section
namespace BCF
variable {N : ℕ}

private theorem wulffRegion_proper {ρ : Field N} (hN : 2 ≤ N) (hρ : NormData ρ)
    {r : ℝ} (hr : 0 < r) : ProperPhase (wulffRegion ρ r) := by
  refine ⟨⟨0, hr, ((hρ.2.1 0).mpr rfl).trans_le hr.le⟩, ?_⟩
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨z, hz⟩ := exists_ne (0 : X N)
  have hp := lt_of_le_of_ne (hρ.1 z) (Ne.symm (mt (hρ.2.1 z).mp hz))
  have he : ρ (((r + 1) / ρ z) • z) = r + 1 := by
    rw [hρ.2.2.1, abs_of_pos (by positivity), div_mul_cancel₀ _ hp.ne']
  exact ⟨((r + 1) / ρ z) • z, fun hx => (lt_add_one r).not_ge (he.symm.trans_le hx.2)⟩

theorem sdWulff {φ : Field N} (hN : 2 ≤ N) (hφ : NormData φ)
    {r : ℝ} (hr : 0 < r) (x : X N) :
    sd (polar φ) (wulffRegion (polar φ) r) x = polar φ x - r := by
  have hρ := hφ.polar_norm
  have hp := wulffRegion_proper hN hρ hr
  refine le_antisymm ?_ (sdOutside hN hρ hp (fun _ hx => hx.2) x)
  -- The value at the centre controls the upper bound along every ray.
  have hz : polar φ 0 = 0 := (hρ.2.1 0).mpr rfl
  have h0 : 0 ∈ wulffRegion (polar φ) r := ⟨hr, hz.trans_le hr.le⟩
  have hi := ed_toReal_le_of_mem hρ 0 h0
  rw [sub_zero, hz] at hi
  have ho : r ≤ (ed (polar φ) (wulffRegion (polar φ) r)ᶜ 0).toReal := by
    refine le_ed_toReal hp.2 fun y hy => ?_
    have hy' : r ≤ polar φ y := le_of_not_ge (fun h => hy ⟨hr, h⟩)
    have h := hρ.diff_bound 0 y
    rw [hz, zero_sub, abs_neg, abs_of_nonneg (hρ.1 _)] at h
    exact hy'.trans h
  have hl := le_of_abs_le (sd_lipschitz hρ hρ.continuous hp x 0)
  rw [sub_zero] at hl
  change sd (polar φ) (wulffRegion (polar φ) r) x -
    ((ed (polar φ) (wulffRegion (polar φ) r) 0).toReal -
      (ed (polar φ) (wulffRegion (polar φ) r)ᶜ 0).toReal) ≤ polar φ x at hl
  linarith only [hi, ho, hl]

private theorem radialBranchStrict {a c : ℝ} (ha : 0 < a) (hc : c < a ^ 2) :
    StrictMonoOn (fun s : ℝ => s + c / s) (Ici a) := by
  intro x hx y hy hxy
  have hxp := ha.trans_le hx
  have hyp := ha.trans_le hy
  have hprod : c < x * y := by
    refine hc.trans_le ?_
    rw [sq]
    exact mul_le_mul hx hy ha.le hxp.le
  have he : y + c / y - (x + c / x) = (y - x) * (x * y - c) / (x * y) := by
    field_simp
    ring
  apply sub_pos.mp
  rw [he]
  exact div_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hprod)) (mul_pos hxp hyp)

private theorem radialBranchSublevel {h r : ℝ} (hN : 2 ≤ N) (hh : 0 < h) (hr : 0 < r)
    (b t : ℝ) :
    let a := criticalSize N h
    let c := ((N : ℝ) - 1) * h
    let u := radiusUpdate N h r b
    (if t ≤ a then a + c / a else t + c / t) ≤ r - b ↔ 0 < u ∧ t ≤ u := by
  intro a c u
  have ha : 0 < a := Real.sqrt_pos_of_pos (by positivity)
  have hc : c < a ^ 2 := by
    have hs : a ^ 2 = ((N : ℝ) + 1) * h := Real.sq_sqrt (by positivity)
    rw [hs]
    exact mul_lt_mul_of_pos_right (by linarith) hh
  let f := fun s : ℝ => s + c / s
  have hmono : StrictMonoOn f (Ici a) := radialBranchStrict ha hc
  have he : (if t ≤ a then a + c / a else t + c / t) = f (max t a) := by
    rcases le_or_gt t a with ht | ht
    · rw [ite_eq_left ht, max_eq_right ht]
    · rw [ite_eq_right ht.not_ge, max_eq_left ht.le]
  rw [he]
  obtain ⟨_, hpos, hroot⟩ := radiusUpdateData hN hh r b
  have hm : max t a ∈ Ici a := mem_Ici.mpr (le_max_right _ _)
  constructor
  · intro ht
    have hu : 0 < u := hpos.mpr ⟨hr, (hmono.monotoneOn ((mem_Ici.mpr (le_refl a))) hm hm).trans ht⟩
    obtain ⟨hau, heq⟩ := hroot hu
    exact ⟨hu, (le_max_left t a).trans ((hmono.le_iff_le hm hau).mp (ht.trans_eq heq.symm))⟩
  · rintro ⟨hu, htu⟩
    obtain ⟨hau, heq⟩ := hroot hu
    exact (hmono.monotoneOn hm hau (max_le htu hau)).trans_eq heq

theorem radiusStep {φ : Field N} {J : Solver N} {h : ℝ}
    (hN : 2 ≤ N) (hφ : NormData φ) (hj : IsSolver φ J) (h₂ : CMNP.compare φ)
    (hh : 0 < h) (w : Signal) (j : ℕ) (r : ℝ) :
    closedStep (polar φ) J 0 w h j (wulffRegion (polar φ) r) =
      wulffRegion (polar φ)
        (radiusUpdate N h r (w (((j:ℝ)+1)*h).toNNReal - w ((j:ℝ)*h).toNNReal)) := by
  let b := w (((j : ℝ) + 1) * h).toNNReal - w ((j : ℝ) * h).toNNReal
  by_cases hr : 0 < r
  · have hρ := hφ.polar_norm
    have hp := wulffRegion_proper hN hρ hr
    have hd : updateData (polar φ) 0 h j (wulffRegion (polar φ) r) =
        fun x => polar φ x + -r := by
      funext x
      simp only [updateData, Pi.zero_apply, intervalIntegral.integral_zero, add_zero,
        sdWulff hN hφ hr, sub_eq_add_neg]
    rw [closedStep, ite_eq_left hp]
    ext x
    rw [mem_ofPred_eq, update_eq, hd, hj.plus h₂ hh hρ.lip]
    have he : J h (polar φ) x + -r + b ≤ 0 ↔ J h (polar φ) x ≤ r - b := by
      constructor <;> intro hx <;> linarith only [hx]
    rw [he, wulffRadialResolvent hN hφ hj h₂ hh]
    exact radialBranchSublevel hN hh hr b (polar φ x)
  · have he : wulffRegion (polar φ) r = ∅ := by
      ext x
      simp [wulffRegion, hr]
    have hu : radiusUpdate N h r b = 0 := by simp [radiusUpdate, hr]
    rw [he, hu, (stationarySteps (polar φ) J 0 w h j (P := ∅) (by simp [ProperPhase])).1]
    ext x
    simp [wulffRegion]

end BCF
end
end

/- BcfLifetime.Grid -/
section
open Filter Set
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

private theorem properlyShifted (x : X N) (P : Set (X N)) :
    ProperPhase ((fun z => z + x) ⁻¹' P) ↔ ProperPhase P := by
  have hs : Function.Surjective (fun z => z + x) := fun y => ⟨y - x, sub_add_cancel _ _⟩
  rw [ProperPhase, ← preimage_compl, hs.nonempty_preimage, hs.nonempty_preimage]
  rfl

private theorem shiftedDistance (ρ : Field N) (x : X N) (P : Set (X N)) (y : X N) :
    sd ρ ((fun z => z + x) ⁻¹' P) y = sd ρ P (y + x) := by
  have hs : Function.Surjective (fun z => z + x) := fun v => ⟨v - x, sub_add_cancel _ _⟩
  have h (Q : Set (X N)) : ed ρ ((fun z => z + x) ⁻¹' Q) y = ed ρ Q (y + x) := by
    unfold ed
    rw [← hs.iInf_comp (fun z => ⨅ _ : z ∈ Q, ENNReal.ofReal (ρ (y + x - z)))]
    simp only [mem_preimage, add_sub_add_right_eq_sub]
  rw [sd, ← preimage_compl, h, h]
  rfl

private theorem shiftedStep {φ : Field N} {J : Solver N} {h : ℝ}
    (hφ : NormData φ) (hj : IsSolver φ J) (h₂ : CMNP.compare φ)
    (hh : 0 < h) (w : Signal) (j : ℕ) (x : X N) (P : Set (X N)) :
    closedStep (polar φ) J 0 w h j ((fun z => z + x) ⁻¹' P) =
      (fun z => z + x) ⁻¹' closedStep (polar φ) J 0 w h j P := by
  by_cases hp : ProperPhase P
  · have hs := (properlyShifted x P).mpr hp
    rw [closedStep, closedStep, ite_eq_left hs, ite_eq_left hp]
    have hd (Q : Set (X N)) : updateData (polar φ) 0 h j Q = sd (polar φ) Q := by
      funext y
      simp only [updateData, Pi.zero_apply, intervalIntegral.integral_zero, add_zero]
    have he : sd (polar φ) ((fun z => z + x) ⁻¹' P) =
        fun y => sd (polar φ) P (y + x) := funext (shiftedDistance _ _ _)
    ext y
    simp only [mem_preimage, mem_ofPred_eq, update_eq, hd, he,
      hj.shift h₂ hh (sd_lip hφ.polar_norm hp)]
  · have hs := mt (properlyShifted x P).mp hp
    rw [closedStep, closedStep, ite_eq_right hs, ite_eq_right hp]

-- Both inclusions propagate, even across a step in which a ball disappears.
private theorem compareWalk {φ : Field N} {J : Solver N} {h : ℝ}
    (hN : 2 ≤ N) (hφ : NormData φ) (hj : IsSolver φ J) (h₂ : CMNP.compare φ)
    (hh : 0 < h) (w : Signal) (x : X N) (r : ℝ) (f : Field N) (l : ℝ) (j : ℕ) :
    let A := fun i => (fun z => z - x) ⁻¹' wulffRegion (polar φ) (radiusWalk N h w r i)
    let P := closedPhase (polar φ) J 0 f w h l
    (A 0 ⊆ P 0 → A j ⊆ P j) ∧ (P 0 ⊆ A 0 → P j ⊆ A j) := by
  intro A P
  have ha (i : ℕ) : A (i + 1) = closedStep (polar φ) J 0 w h i (A i) := by
    dsimp only [A]
    simp only [sub_eq_add_neg, shiftedStep hφ hj h₂ hh, radiusStep hN hφ hj h₂ hh]
    rfl
  have hp (i : ℕ) : P (i + 1) = closedStep (polar φ) J 0 w h i (P i) := rfl
  induction j with
  | zero => exact ⟨id, id⟩
  | succ i ih =>
    rw [ha, hp]
    exact ⟨fun hsub => closedStep_mono hφ.polar_norm (localForce_zero _) hj h₂ w hh i (ih.1 hsub),
      fun hsub => closedStep_mono hφ.polar_norm (localForce_zero _) hj h₂ w hh i (ih.2 hsub)⟩

private theorem fixedTimeGrid {φ f : Field N} {J : Solver N}
    {w : Signal} {U : Y N → ℝ} {t : ℝ≥0}
    (hu : HasLimit (polar φ) J 0 f w U) (ht : 0 < t) (x : X N) :
    Tendsto (fun n : ℕ =>
      gridValue (polar φ) J 0 f w ((t : ℝ) / ((n : ℝ) + 1)) x (n + 1))
        atTop (𝓝 (U (x,t))) := by
  let h (n : ℕ) := (t : ℝ) / ((n : ℝ) + 1)
  have hh (n : ℕ) : 0 < h n := div_pos (NNReal.coe_pos.mpr ht) (by positivity)
  have hlim : Tendsto h atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hh⟩
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_div_atTop _
  refine ((hu.atPoint (x,t)).comp hlim).congr' (Eventually.of_forall fun n => ?_)
  have he : (((n + 1 : ℕ) : ℝ)) * h n = (t : ℝ) := by
    rw [Nat.cast_succ]
    exact mul_div_cancel₀ _ (by positivity)
  have hf : ⌊(t : ℝ) / h n⌋₊ = n + 1 := by
    rw [← he, mul_div_cancel_right₀ _ (hh n).ne', Nat.floor_natCast]
  change gridValue (polar φ) J 0 f w (h n) x ⌊(t : ℝ) / h n⌋₊ = _
  rw [hf]

/-- The negative level excludes the centre of an inner ball after extinction. -/
theorem innerWalkExtinct {φ : Field N} {J : Solver N} {E : Set (X N)}
    {w : Signal} {U : Y N → ℝ} {t : ℝ≥0} {x : X N} {r ε : ℝ}
    (hN : 2 ≤ N) (hφ : NormData φ) (hj : IsSolver φ J) (h₂ : CMNP.compare φ)
    (he : ProperPhase E) (hu : HasLimit (polar φ) J 0 (sd (polar φ) E) w U)
    (ht : 0 < t) (hr : 0 < r) (hε : 0 < ε) (hεr : ε < r)
    (hin : {z | polar φ (z - x) ≤ r} ⊆ E) (hdead : ∀ y, 0 ≤ U (y,t)) :
    ∀ᶠ n : ℕ in atTop, radiusWalk N ((t : ℝ) / ((n : ℝ) + 1)) w (r - ε) (n + 1) = 0 := by
  have hρ := hφ.polar_norm
  have hp := (properlyShifted x E).mpr he
  have hsub : wulffRegion (polar φ) r ⊆ (fun z => z + x) ⁻¹' E := by
    intro z hz
    apply hin
    change polar φ (z + x - x) ≤ r
    rw [add_sub_cancel_right]
    exact hz.2
  have hw : ProperPhase (wulffRegion (polar φ) r) :=
    ⟨⟨0, hε.trans hεr, ((hρ.2.1 0).mpr rfl).trans_le hr.le⟩,
      hp.2.mono (compl_subset_compl_of_subset hsub)⟩
  have hi : (fun z => z - x) ⁻¹' wulffRegion (polar φ) (r - ε) ⊆
      {z | sd (polar φ) E z ≤ -ε} := by
    intro z hz
    have hs := sd_anti (polar φ) hw hp hsub (z - x)
    rw [shiftedDistance, sub_add_cancel, sdWulff hN hφ hr] at hs
    have hzy : polar φ (z - x) ≤ r - ε := hz.2
    exact hs.trans (by linarith only [hzy])
  have hl := fixedTimeGrid hu ht x
  have hx : -ε < U (x,t) := (neg_lt_zero.mpr hε).trans_le (hdead x)
  filter_upwards [hl.eventually (eventually_gt_nhds hx)] with n hn
  let h := (t : ℝ) / ((n : ℝ) + 1)
  have hh : 0 < h := div_pos (NNReal.coe_pos.mpr ht) (by positivity)
  have hcomp := (compareWalk hN hφ hj h₂ hh w x (r - ε) (sd (polar φ) E) (-ε) (n + 1)).1 hi
  have hnn : 0 ≤ radiusWalk N h w (r - ε) (n + 1) :=
    (radiusUpdateData hN hh (radiusWalk N h w (r - ε) n)
      (w (((n : ℝ) + 1) * h).toNNReal - w ((n : ℝ) * h).toNNReal)).1
  apply le_antisymm _ hnn
  by_contra! hpos
  have hm := hcomp (a := x) ⟨hpos, ((hρ.2.1 _).mpr (sub_self x)).trans_le hpos.le⟩
  exact hn.not_ge ((gridSandwich hN hφ hρ hj h₂ (localForce_zero _) hh
    (sd_lip hρ he).continuous w x (n + 1) (-ε)).2 hm)

/-- A negative value forces the outer ball at a positive level to survive. -/
theorem outerWalkPositive {φ : Field N} {J : Solver N} {E : Set (X N)}
    {w : Signal} {U : Y N → ℝ} {t : ℝ≥0} {x : X N} {r ε : ℝ}
    (hN : 2 ≤ N) (hφ : NormData φ) (hj : IsSolver φ J) (h₂ : CMNP.compare φ)
    (he : ProperPhase E) (hu : HasLimit (polar φ) J 0 (sd (polar φ) E) w U)
    (ht : 0 < t) (hr : 0 ≤ r) (hε : 0 < ε)
    (hout : E ⊆ {z | polar φ (z - x) ≤ r}) (hlive : ∃ y, U (y,t) < 0) :
    ∀ᶠ n : ℕ in atTop, 0 < radiusWalk N ((t : ℝ) / ((n : ℝ) + 1)) w (r + ε) (n + 1) := by
  have hρ := hφ.polar_norm
  have hp := (properlyShifted x E).mpr he
  have hb : ∀ z ∈ (fun z => z + x) ⁻¹' E, polar φ z ≤ r := by
    intro z hz
    have h : polar φ (z + x - x) ≤ r := hout hz
    rwa [add_sub_cancel_right] at h
  have hi : {z | sd (polar φ) E z ≤ ε} ⊆
      (fun z => z - x) ⁻¹' wulffRegion (polar φ) (r + ε) := by
    intro z hz
    have hs := sdOutside hN hρ hp hb (z - x)
    rw [shiftedDistance, sub_add_cancel] at hs
    exact ⟨add_pos_of_nonneg_of_pos hr hε, sub_le_iff_le_add'.mp (hs.trans hz)⟩
  obtain ⟨y, hy⟩ := hlive
  filter_upwards [(fixedTimeGrid hu ht y).eventually (eventually_lt_nhds (hy.trans hε))]
    with n hn
  let h := (t : ℝ) / ((n : ℝ) + 1)
  have hh : 0 < h := div_pos (NNReal.coe_pos.mpr ht) (by positivity)
  have hcomp := (compareWalk hN hφ hj h₂ hh w x (r + ε) (sd (polar φ) E) ε (n + 1)).2 hi
  have hm := (gridSandwich hN hφ hρ hj h₂ (localForce_zero _) hh
    (sd_lip hρ he).continuous w y (n + 1) ε).1 hn
  exact (hcomp hm).1

end BCF
end
end

/- BcfLifetime.Tails -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

-- Fatou's inequality for events. The tail intersections increase to the event
-- of eventual membership, which contains A.
private theorem eventMass_le_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : Set Ω} {F : ℕ → Set Ω} {c : ℝ}
    (hlim : Tendsto (fun n => μ.real (F n)) atTop (𝓝 c))
    (hA : ∀ ω ∈ A, ∀ᶠ n in atTop, ω ∈ F n) :
    μ.real A ≤ c := by
  let G (k : ℕ) := {ω | ∀ n ≥ k, ω ∈ F n}
  have hm : Monotone G := by
    intro i j hij ω hω
    exact fun n hn => hω n (hij.trans hn)
  have hs : A ⊆ ⋃ k, G k := by
    intro ω hω
    exact mem_iUnion.mpr (eventually_atTop.mp (hA ω hω))
  have hg : Tendsto (fun n => μ.real (G n)) atTop (𝓝 (μ.real (⋃ k, G k))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp
      (tendsto_measure_iUnion_atTop hm)
  refine (measureReal_mono hs).trans (le_of_tendsto_of_tendsto hg hlim ?_)
  exact Eventually.of_forall fun n => measureReal_mono (fun _ hω => hω n le_rfl)

theorem lifetimeTails {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Ω → PathSpace} (hw : HasLaw W wienerMeasure μ)
    {φ : Field N} {J : Solver N} {E : Set (X N)} {β : ℝ} {S : FlowMap N}
    (hN : 2 ≤ N) (hφ : NormData φ) (hj : IsSolver φ J) (h₂ : CMNP.compare φ)
    (he : ProperPhase E) (hβ : 0 < β)
    (hl : ∀ ω, HasLimit (polar φ) J 0 (sd (polar φ) E) (β • W ω : PathSpace)
      (S (β • W ω)))
    (hm : Measurable (fun ω => lifetime (S (β • W ω))))
    (hcrit : ∀ ω, ∀ t : ℝ≥0, (t : ℝ≥0∞) < lifetime (S (β • W ω)) ↔
      ∃ x, S (β • W ω) (x,t) < 0)
    (x y : X N) (r R : ℝ) (hr : 0 < r)
    (hin : {z | polar φ (z-x) ≤ r} ⊆ E) (hout : E ⊆ {z | polar φ (z-y) ≤ R})
    (t : ℝ≥0) (ht : 0 < t) :
    gammaMeasure (lifetimeShape N β) 1 (Iio (r^2 / (2 * β^2 * (t : ℝ)))) ≤
      μ {ω | (t : ℝ≥0∞) < lifetime (S (β • W ω))} ∧
    μ {ω | (t : ℝ≥0∞) < lifetime (S (β • W ω))} ≤
      gammaMeasure (lifetimeShape N β) 1 (Iio (R^2 / (2 * β^2 * (t : ℝ)))) := by
  let A := {ω | (t : ℝ≥0∞) < lifetime (S (β • W ω))}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hm
  have ht' := NNReal.coe_pos.mpr ht
  have hR : 0 ≤ R := by
    obtain ⟨z, hz⟩ := he.1
    exact (hφ.polar_norm.1 (z - y)).trans (hout hz)
  let h (n : ℕ) := (t : ℝ) / ((n : ℝ) + 1)
  have hh (n : ℕ) : 0 < h n := div_pos ht' (by positivity)
  let F (q : ℝ) (n : ℕ) :=
    {ω | 0 < radiusWalk N (h n) (β • W ω : PathSpace) q (n + 1)}
  have hF (q : ℝ) (n : ℕ) : NullMeasurableSet (F q n) μ :=
    hw.aemeasurable.nullMeasurableSet_preimage (measurableSet_radiusWalk_pos N β (h n) (n+1) q)
  have hlim (q : ℝ) (hq : 0 < q) :
      Tendsto (fun n => μ.real (F q n)) atTop (𝓝 (heatTail N β q t)) := by
    refine (chanceLimit hN hβ ht' hq).congr fun n => ?_
    exact ((hw.measureReal_eq (measurableSet_radiusWalk_pos N β (h n) (n+1) q)).trans
      (wienerMeasure_radiusWalk_pos N β (hh n) (n+1) q)).symm
  have hlow (ε : ℝ) (hε : 0 < ε) (hεr : ε < r) : heatTail N β (r - ε) t ≤ μ.real A := by
    have hc : Tendsto (fun n => μ.real (F (r - ε) n)ᶜ) atTop
        (𝓝 (μ.real univ - heatTail N β (r - ε) t)) := by
      refine (tendsto_const_nhds.sub (hlim (r - ε) (sub_pos.mpr hεr))).congr fun n => ?_
      exact (measureReal_compl₀ (hF _ _)).symm
    have hbound : μ.real Aᶜ ≤ μ.real univ - heatTail N β (r - ε) t := by
      refine eventMass_le_limit hc ?_
      intro ω hω
      have hd : ∀ z, 0 ≤ S (β • W ω) (z,t) := by
        intro z
        exact le_of_not_gt fun hz => hω ((hcrit ω t).mpr ⟨z, hz⟩)
      filter_upwards [innerWalkExtinct hN hφ hj h₂ he (hl ω) ht hr hε hεr hin hd] with n hn
      exact fun hpos => (lt_irrefl (0 : ℝ)) (lt_of_lt_of_eq hpos hn)
    rw [measureReal_compl hA] at hbound
    exact (sub_le_sub_iff_left _).mp hbound
  have hupp (ε : ℝ) (hε : 0 < ε) : μ.real A ≤ heatTail N β (R + ε) t := by
    refine eventMass_le_limit (hlim _ (add_pos_of_nonneg_of_pos hR hε)) ?_
    intro ω hω
    exact outerWalkPositive hN hφ hj h₂ he (hl ω) ht hR hε hout ((hcrit ω t).mp hω)
  have : IsProbabilityMeasure (gammaMeasure (lifetimeShape N β) 1) :=
    isProbabilityMeasure_gammaMeasure (lifetimeShape_pos hN β) one_pos
  have hzero : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  constructor
  · apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    have hs : Tendsto (fun ε : ℝ => r - ε) (𝓝[>] 0) (𝓝 r) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := r)).sub hzero
    have hc := (heatTail_continuousAt hN hβ r ht').tendsto.comp
      (hs.prodMk_nhds tendsto_const_nhds)
    refine le_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin, hzero.eventually (eventually_lt_nhds hr)] with ε hε he'
    exact hlow ε hε he'
  · apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    have hs : Tendsto (fun ε : ℝ => R + ε) (𝓝[>] 0) (𝓝 R) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := R)).add hzero
    have hc := (heatTail_continuousAt hN hβ R ht').tendsto.comp
      (hs.prodMk_nhds tendsto_const_nhds)
    refine ge_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hupp ε hε

end BCF
end
end

/- BcfLifetime.Theorem15 -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

theorem theorem15 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {φ ψ : Field N} {g : Force N} {E : Set (X N)} {β c C : ℝ}
    (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (h₁ : CMNP.existsLip φ) (h₂ : CMNP.compare φ) (hcv : CMNP.converges φ ψ)
    (hg : LocalForce (polar ψ) g)
    (hbd : Bornology.IsBounded E) (hcl : IsClosed E) (hne : (interior E).Nonempty)
    (hβ : 0 < β) (hc : 0 < c) (hcC : c ≤ C)
    (hcomp : ∀ x, c * polar φ x ≤ polar ψ x ∧ polar ψ x ≤ C * polar φ x) :
    ∃ W : Ω → PathSpace, StronglyMeasurable W ∧ HasLaw W wienerMeasure μ ∧
    (∀ ω, W ω 0 = 0) ∧ (∀ᵐ ω ∂μ, ∀ s, W ω s = B s ω) ∧
    (∃ J, IsSolver φ J) ∧ ∀ J, IsSolver φ J →
    ∃ S : FlowMap N, Continuous S ∧
      (∀ w : PathSpace, GoodPath w →
        HasLimit (polar ψ) J g (sd (polar ψ) E) w (S w)) ∧
      let T := fun ω => lifetime (S (β • W ω))
      Measurable T ∧
      (∀ ω, ∀ t : ℝ≥0, (t : ℝ≥0∞) < T ω ↔ ∃ x, S (β • W ω) (x,t) < 0) ∧
      ForcedLifetime μ T (polar ψ) g β c C ∧
      (g = 0 → UnforcedLifetime μ T N β c C) ∧
      (g = 0 → ψ = φ → NaturalLifetime μ T (polar φ) E β) := by
  obtain ⟨W,hm,hw,h0,hi,hex,hs⟩ :=
    lifetimeFirstTwo hB hN hφ hψ h₁ h₂ hcv hg hbd hcl hne hβ hc hcC hcomp
  refine ⟨W,hm,hw,h0,hi,hex,?_⟩
  intro J hj
  obtain ⟨S,hS,hl,ht,hcrit,hf,hu⟩ := hs J hj
  refine ⟨S,hS,hl,ht,hcrit,hf,hu,?_⟩
  intro hg0 hψφ
  subst ψ
  subst g
  have he : ProperPhase E := by
    let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    refine ⟨hne.mono interior_subset, nonempty_compl.mpr (fun h => ?_)⟩
    rw [h] at hbd
    exact NormedSpace.unbounded_univ ℝ (X N) hbd
  have hfull (ω : Ω) := hl (β • W ω)
    ⟨(β • W ω : PathSpace).continuous, by simp [h0]⟩
  exact naturalLifetimeOfTails hN hφ.polar_norm hbd hcl hne hβ ht (hu rfl).1
    (lifetimeTails hw hN hφ hj h₂ he hβ hfull ht hcrit)

end BCF
end
end
