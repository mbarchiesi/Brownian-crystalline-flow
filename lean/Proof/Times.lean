module

public import Proof.Fronts
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Probability.BrownianMotion.Reflection

@[expose] public section

/- BcfFront.Full -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem theorem13Full {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {φ ψ : Field N} {g : Force N} {E : Set (X N)}
    (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (h₁ : CMNP.existsLip φ) (h₂ : CMNP.compare φ) (hcv : CMNP.converges φ ψ)
    (hg : LocalForce (polar ψ) g) (he : Initial (polar ψ) E) :
    ∃ W : Ω → PathSpace, StronglyMeasurable W ∧ HasLaw W wienerMeasure μ ∧
    (∀ ω, W ω 0 = 0) ∧ (∀ᵐ ω ∂μ, ∀ s, W ω s = B s ω) ∧
    (∃ J, IsSolver φ J) ∧ ∀ J, IsSolver φ J →
    ∃ S : FlowMap N, Continuous S ∧
      (∀ w : PathSpace, GoodPath w →
        Evolution (polar ψ) J g (sd (polar ψ) E) w (S w) ∧
        MeshStability (polar ψ) J g (sd (polar ψ) E) w (S w)) ∧
      ∀ (β M G : ℝ) (t : ℝ≥0), 0 < β → 0 < t → 0 ≤ M →
      (∀ᵐ s ∂(volume.restrict (Icc 0 (t : ℝ))), Bounds (polar ψ) g G M s) →
      FrontAt μ ψ (β * cWeight M t) (fun ω x => S (β • W ω) (x,t)) ∧
      CommonLevel μ (polar ψ) (β * cWeight M t) E (fun ω x => S (β • W ω) (x,t)) ∧
      (Bornology.IsBounded E → ∃ R : ℝ, ∀ x ∈ E, polar ψ x ≤ R) ∧
      ∀ F : Ω → Set (X N),
        (F = (fun ω => {x | S (β • W ω) (x,t) < 0}) ∨
         F = (fun ω => {x | S (β • W ω) (x,t) ≤ 0})) →
        perimeterBounds μ ψ (β * cWeight M t) F ∧
        tubeBounds μ (polar ψ) (β * cWeight M t) F ∧
        profileBounds (polar ψ) (β * cWeight M t) (occupation μ F) ∧
        (Bornology.IsBounded E →
          TotalEstimate μ ψ (β * cWeight M t) F ∧
          ∀ R : ℝ, (∀ x ∈ E, polar ψ x ≤ R) →
            GaussianTail (polar ψ) (occupation μ F) (R + G * (t : ℝ)) (β * Real.sqrt t)) := by
  obtain ⟨W,hm,hw,h0,hi,hex,hsol⟩ := theorem13 hB hN hφ hψ h₁ h₂ hcv hg he
  refine ⟨W,hm,hw,h0,hi,hex,?_⟩
  intro J hj
  obtain ⟨S,hs,hl,hp⟩ := hsol J hj
  have hf : UniformContinuous (sd (polar ψ) E) := by
    obtain ⟨_,h⟩ := sd_lip hψ.polar_norm he.1
    exact h.uniformContinuous
  refine ⟨S,hs,?_,?_⟩
  · intro w hgood
    have hu := hl w hgood
    refine ⟨⟨fun _ hh => levelFinite hN hφ hψ.polar_norm hj h₂ hg hh hf.continuous w,
      hu,hu.trace⟩,?_⟩
    obtain ⟨S',_,_,hl',_⟩ := lemma41 hN hφ hψ hj h₂ hcv hg hf
    rw [hu.unique (hl' w hgood).1]
    exact (hl' w hgood).2
  intro β M G t hβ ht hM hb
  obtain ⟨hfro,hq,hbnd⟩ := hp β M G t hβ ht hM hb
  refine ⟨hfro,hq,?_,?_⟩
  · intro hd
    obtain ⟨R,hR,_⟩ := hbnd hd
    exact ⟨R,hR⟩
  intro F hF
  let V (ω : Ω) (x : X N) := S (β • W ω) (x,t)
  have hc (ω : Ω) : Continuous (V ω) :=
    (S (β • W ω)).continuous.comp (continuous_id.prodMk continuous_const)
  have hx (x : X N) : Measurable (fun ω => V ω x) := by
    have hu : Continuous (fun w : PathSpace => S (β • w) (x,t)) :=
      (continuous_eval_const (x,t)).comp (hs.comp (show Continuous (fun w : PathSpace => β • w) by fun_prop))
    exact hu.measurable.comp hm.measurable
  obtain ⟨ν,Z,A,q,hν,hlaw,hmeas,hcases,_,hid,_⟩ := hq
  have hk := mul_pos hβ (cWeight_pos M ht)
  have estimates : perimeterBounds μ ψ (β * cWeight M t) F ∧
      tubeBounds μ (polar ψ) (β * cWeight M t) F ∧
      profileBounds (polar ψ) (β * cWeight M t) (occupation μ F) := by
    rcases hF with rfl | rfl
    · exact (phaseEstimates hlaw false hN hψ hk hcases hmeas (F := fun ω => {x | V ω x < 0})
        (hid.mono fun _ h => Set.ext fun x => (h x).1) V hc hx (fun _ => rfl)).2
    · exact (phaseEstimates hlaw true hN hψ hk hcases hmeas (F := fun ω => {x | V ω x ≤ 0})
        (hid.mono fun _ h => Set.ext fun x => (h x).2.1) V hc hx (fun _ => rfl)).2
  refine ⟨estimates.1,estimates.2.1,estimates.2.2,?_⟩
  intro hd
  obtain ⟨_,_,hest⟩ := hbnd hd
  have tot := (hest F hF).2
  refine ⟨tot,?_⟩
  intro R hR
  have hout (ω) (x) (hx : x ∈ F ω) :
      polar ψ x - (R + G * (t : ℝ)) + β * W ω t ≤ 0 := by
    have hu : S (β • W ω) (x,t) ≤ 0 := by
      rcases hF with rfl | rfl
      · exact le_of_lt hx
      · exact hx
    have hp : GoodPath (β • W ω : PathSpace) := by
      refine ⟨(β • W ω : PathSpace).continuous, ?_⟩
      change β * W ω 0 = 0
      rw [h0, mul_zero]
    have h := outsideEstimate hN hφ hψ.polar_norm hj h₂ hg hb he.1 hR hp
      (hl (β • W ω) hp) x (t := t) le_rfl
    change polar ψ x - R + β * W ω t - G * (t : ℝ) ≤ S (β • W ω) (x,t) at h
    linarith
  have hD := mul_pos hβ (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr ht))
  exact (totalFromTail hψ hD estimates.1 tot.1 (fun x => (tot.2.1 x).1)
    (occupationTail hw ht hβ hout)).1

end BCF
end
end

/- BcfTimes.Tube -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti Metric
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF

variable {N : ℕ}

/-- Condition a test of the stopped path on a radius measured on future increments. -/
theorem randomTube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → PathSpace} (hm : Measurable W) (hw : HasLaw W wienerMeasure μ)
    (s : ℝ≥0) {D : PathSpace → ℝ≥0∞} (hD : Measurable D)
    {L : ℝ≥0∞} (hbd : ∀ r : ℝ, 0 ≤ r →
      μ {ω | D (pastPath s (W ω)) ≤ ENNReal.ofReal r} ≤ L * ENNReal.ofReal r)
    {R : PathSpace → ℝ} (hR : Measurable R) (hp : ∀ w, 0 ≤ R w) :
    μ {ω | D (pastPath s (W ω)) ≤ ENNReal.ofReal (R (futurePath s (W ω)))} ≤
      L * ∫⁻ w, ENNReal.ofReal (R w) ∂wienerMeasure := by
  let Z := fun w => (pastPath s w, futurePath s w)
  let A := {p : PathSpace × PathSpace | D p.1 ≤ ENNReal.ofReal (R p.2)}
  have hmA : MeasurableSet A := measurableSet_le (hD.comp measurable_fst)
    (hR.comp measurable_snd).ennreal_ofReal
  have hpast := measurable_pastPath s
  have hfuture := measurable_futurePath s
  have hmZ : Measurable Z := hpast.prodMk hfuture
  have hprod : wienerMeasure.map Z =
      (wienerMeasure.map (pastPath s)).prod wienerMeasure := by
    simpa only [map_futurePath] using
      (indepFun_pastPath_futurePath s).map_prod_eq_prod_map_map
        hpast.aemeasurable hfuture.aemeasurable
  change μ ((Z ∘ W) ⁻¹' A) ≤ _
  rw [← Measure.map_apply (hmZ.comp hm) hmA, ← Measure.map_map hmZ hm,
    hw.map_eq, hprod, Measure.prod_apply_symm hmA,
    ← lintegral_const_mul L hR.ennreal_ofReal]
  apply lintegral_mono
  intro w
  have hsec : MeasurableSet ((fun v => (v,w)) ⁻¹' A) :=
    hmA.preimage (measurable_id.prodMk measurable_const)
  dsimp only
  rw [← hw.map_eq, Measure.map_map hpast hm, Measure.map_apply (hpast.comp hm) hsec]
  exact hbd (R w) (hp w)

private theorem cWeight_le {M : ℝ} (hM : 0 ≤ M) {a s : ℝ≥0} (has : a ≤ s) :
    cWeight M a ≤ cWeight M s := by
  have h : (a : ℝ) ≤ s := has
  rcases hM.eq_or_lt with hM|hM
  · rw [← hM, cWeight_zero, cWeight_zero]
    exact Real.sqrt_le_sqrt h
  rw [cWeight_of_pos hM, cWeight_of_pos hM]
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_sub_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left h (by nlinarith))) _

/-- Linear form of the whole-front estimate, uniform away from time zero. -/
theorem uniformFrontBound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ψ : Field N} {β M : ℝ} {a : ℝ≥0}
    (hβ : 0 < β) (hM : 0 ≤ M) (ha : 0 < a) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ s : ℝ≥0, a ≤ s → ∀ V : Ω → Field N,
      FrontAt μ ψ (β * cWeight M s) V → ∀ (x : X N) (r : ℝ), 0 ≤ r →
        μ {ω | ed (polar ψ) {y | V ω y = 0} x ≤ ENNReal.ofReal r} ≤ L * ENNReal.ofReal r := by
  let K := (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹.toNNReal
  let L : ℝ := 2 * K / (β * cWeight M a)
  have ha' := mul_pos hβ (cWeight_pos M ha)
  have hL : 0 ≤ L := div_nonneg (by positivity) ha'.le
  refine ⟨ENNReal.ofReal L, ENNReal.ofReal_ne_top, ?_⟩
  intro s has V hv x r hr
  have hs := mul_pos hβ (cWeight_pos M (ha.trans_le has))
  have hd := (Probability.lipschitzWith_cdf_gaussianReal 0 (v := 1) one_ne_zero).dist_le_mul
    (r / (β * cWeight M s)) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hr hs.le),
    Probability.cdf_gaussianReal_self 0 one_ne_zero] at hd
  have h := (le_abs_self _).trans hd
  have hk : β * cWeight M a ≤ β * cWeight M s :=
    mul_le_mul_of_nonneg_left (cWeight_le hM has) hβ.le
  have hlin : 2 * cdf (gaussianReal 0 1) (r / (β * cWeight M s)) - 1 ≤ L * r := by
    calc
      _ ≤ 2 * ((K : ℝ) * (r / (β * cWeight M s))) := by linarith
      _ ≤ 2 * ((K : ℝ) * (r / (β * cWeight M a))) := by
        gcongr
      _ = L * r := by unfold L; ring
  have hprob := ((hv.2.2 x r hr).2).trans hlin
  rw [← ENNReal.ofReal_mul hL]
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] using
    ENNReal.ofReal_le_ofReal hprob

end BCF
end
end

/- BcfTimes.Swept -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

/-- If the front sweeps over `x` during the time slab, then the initial front
meets the closed ρ-ball of radius `R` about `x`, yielding the stated σ-distance. -/
theorem sweptInclusion {ρ σ : Field N} {g : Force N} {w : Signal} {U : Y N → ℝ}
    {c C G M T R : ℝ} {s δ : ℝ≥0}
    (hρ : NormData ρ) (hσ : NormData σ) (hc : 0 < c) (hC : 0 < C)
    (hcomp : ∀ y, σ y ≤ C * ρ y) (hu : Continuous U) (hrange : RangeBound ρ g σ w c U)
    (hT : 0 < T) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hR : 0 < R) (hd : 0 < δ) (hend : (s : ℝ) + (δ : ℝ) ≤ T)
    (ha : (δ : ℝ) ≤ c * R ^ 2 / (64 * (N : ℝ)))
    (hw : ∀ v ∈ Icc s (s + δ), G * (δ : ℝ) + |w v - w s| ≤ c * R / 4)
    (x : X N) (hx : ∃ t ∈ Icc s (s + δ), U (x,t) = 0) :
    ed σ {y | U (y,s) = 0} x ≤ ENNReal.ofReal (C * R) := by
  obtain ⟨t, ht, ht0⟩ := hx
  let K : Set (X N) := {y | ρ (y - x) ≤ R}
  have hK : IsCompact K := by
    simpa only [hρ.bipolar_eq] using hρ.polar_norm.compactWulff x R
  have hconv : Convex ℝ K := by
    simpa only [hρ.bipolar_eq] using hρ.polar_norm.convexWulff x R
  have hcenter : ρ (x - x) = 0 := (hρ.2.1 _).mpr (sub_self x)
  have hne : K.Nonempty := ⟨x, hcenter.trans_le hR.le⟩
  let V : X N → ℝ := fun y => U (y, s)
  have hV : Continuous V := hu.comp (continuous_id.prodMk continuous_const)
  obtain ⟨a, haK, _, hlo⟩ := hK.exists_sInf_image_eq_and_le hne hV.continuousOn
  obtain ⟨b, hbK, _, hhi⟩ := hK.exists_sSup_image_eq_and_ge hne hV.continuousOn
  have hr := hrange hc T G M hT hG hM hb x R hR s δ hd hend ha hw (V a) (V b)
    (fun y hy => ⟨hlo y hy, hhi y hy⟩) x (hcenter.trans_le (by positivity)) t ht
  rw [ht0] at hr
  obtain ⟨y, hy, hy0⟩ := hconv.isPreconnected.intermediate_value haK hbK hV.continuousOn
    (show (0 : ℝ) ∈ Icc (V a) (V b) from hr)
  have hs : σ (x - y) = σ (y - x) := by
    simpa only [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] using hσ.2.2.1 (-1) (y - x)
  exact (ed_le_of_mem σ x (show y ∈ {z | U (z,s) = 0} from hy0)).trans
    (ENNReal.ofReal_le_ofReal (hs.trans_le ((hcomp _).trans (mul_le_mul_of_nonneg_left hy hC.le))))

/-- Existence of a hitting time in the closed interval is jointly measurable.
The compact time coordinate is projected out before pulling back to Ω. -/
theorem measurableSwept {Ω : Type*} [MeasurableSpace Ω] {U : Ω → C(Y N, ℝ)}
    (hm : StronglyMeasurable U) (s δ : ℝ≥0) :
    MeasurableSet {z : Ω × X N | ∃ t ∈ Icc s (s + δ), U z.1 (z.2,t) = 0} := by
  let A : Set ((C(Y N, ℝ) × X N) × Icc s (s + δ)) := {p | p.1.1 (p.1.2, p.2) = 0}
  have hA : IsClosed A := by
    apply isClosed_eq _ continuous_const
    exact continuous_fst.fst.eval (continuous_fst.snd.prodMk
      (continuous_subtypeVal.comp continuous_snd))
  have hmZ : Measurable (fun z : Ω × X N => (U z.1, z.2)) :=
    (hm.measurable.comp measurable_fst).prodMk measurable_snd
  have heq : {z : Ω × X N | ∃ t ∈ Icc s (s + δ), U z.1 (z.2,t) = 0} =
      (fun z : Ω × X N => (U z.1, z.2)) ⁻¹' (Prod.fst '' A) := by
    ext z
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨((U z.1, z.2), ⟨t, ht⟩), h, rfl⟩
    · rintro ⟨⟨p, t⟩, h, hp⟩
      change p = (U z.1, z.2) at hp
      subst p
      exact ⟨t, t.property, h⟩
  rw [heq]
  exact hmZ (isClosedMap_fst_of_compactSpace _ hA).measurableSet

end BCF
end
end

/- BcfTimes.Maximum -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF

private def unitMaximum (w : PathSpace) : ℝ := sSup (w '' Iic (1 : ℝ≥0))

private lemma compactUnitTimes : IsCompact (Iic (1 : ℝ≥0)) :=
  Icc_bot (a := (1 : ℝ≥0)) ▸ isCompact_Icc

private lemma unitMaximum_continuous : Continuous unitMaximum :=
  compactUnitTimes.continuous_sSup (f := fun w : PathSpace => ⇑w) continuous_eval

private lemma unitMaximum_integrable : Integrable unitMaximum wienerMeasure := by
  have hlaw := isBrownianReal_eval_wienerMeasure.hasLaw_iSup_Iic_map_abs 1
  have heq : unitMaximum = (fun w : PathSpace => ⨆ t : Iic (1 : ℝ≥0), w t) := by
    funext w
    rw [unitMaximum, Set.image_eq_range]
    rfl
  rw [heq]
  apply hlaw.integrable
  apply (integrable_map_measure aestronglyMeasurable_id
    continuous_abs.measurable.aemeasurable).mpr
  exact (IsGaussian.integrable_id (μ := gaussianReal 0 1)).abs

/-- This quantity dominates the absolute value even on paths not starting at zero. -/
private def unitMajorant (w : PathSpace) : ℝ := |unitMaximum w| + |unitMaximum (-w)|

private lemma unitMajorant_nonneg (w : PathSpace) : 0 ≤ unitMajorant w :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

private lemma le_unitMajorant (w : PathSpace) (u : ℝ≥0) (hu : u ≤ 1) :
    |w u| ≤ unitMajorant w := by
  have h (v : PathSpace) : v u ≤ |unitMaximum v| :=
    (le_csSup (compactUnitTimes.image v.continuous).bddAbove
      (Set.mem_image_of_mem v (mem_Iic.mpr hu))).trans (le_abs_self _)
  exact abs_le'.mpr ⟨le_add_of_le_of_nonneg (h w) (abs_nonneg _),
    le_add_of_nonneg_of_le (abs_nonneg _) (h (-w))⟩

private lemma unitMajorant_measurable : Measurable unitMajorant :=
  unitMaximum_continuous.abs.measurable.add
    (unitMaximum_continuous.abs.measurable.comp measurable_neg)

private lemma unitMajorant_integrable : Integrable unitMajorant wienerMeasure := by
  have hh := unitMaximum_integrable
  have h : HasLaw (fun w : PathSpace => -w) wienerMeasure wienerMeasure :=
    ⟨measurable_neg.aemeasurable, map_neg_wienerMeasure⟩
  exact hh.abs.add (h.integrable_comp hh).abs

/-- A measurable all-path majorant with Brownian square-root scaling in expectation. -/
theorem wienerMaxBound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ≥0, 0 < δ → δ ≤ 1 →
      ∃ R : PathSpace → ℝ, Measurable R ∧ (∀ w, 0 ≤ R w) ∧
        (∀ w : PathSpace, ∀ u : ℝ≥0, u ≤ δ → |w u| ≤ R w) ∧
        (∫⁻ w, ENNReal.ofReal (R w) ∂wienerMeasure) ≤ ENNReal.ofReal (C * Real.sqrt δ) := by
  have hi := unitMajorant_integrable
  refine ⟨∫ w, unitMajorant w ∂wienerMeasure, integral_nonneg unitMajorant_nonneg, ?_⟩
  intro δ hδ _
  let W : PathSpace → PathSpace := fun w =>
    ⟨fun t => (Real.sqrt δ)⁻¹ * w (δ * t), by fun_prop⟩
  have hm : Measurable W :=
    ContinuousMap.measurable_iff_eval.mpr fun t =>
      (ContinuousMap.measurable_eval (δ * t)).const_mul _
  have hw : HasLaw W wienerMeasure wienerMeasure :=
    ⟨hm.aemeasurable, map_scale_wienerMeasure hδ.ne'⟩
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hδ)
  have hn (w : PathSpace) : 0 ≤ Real.sqrt δ * unitMajorant (W w) :=
    mul_nonneg hs.le (unitMajorant_nonneg _)
  refine ⟨fun w => Real.sqrt δ * unitMajorant (W w),
    (unitMajorant_measurable.comp hm).const_mul _, hn, ?_, ?_⟩
  · intro w u hu
    have hu' := le_unitMajorant (W w) (u / δ) ((div_le_one hδ).mpr hu)
    have heq : w u = Real.sqrt δ * W w (u / δ) := by
      simp only [W, ContinuousMap.coe_mk, mul_div_cancel₀ _ hδ.ne',
        mul_inv_cancel_left₀ hs.ne']
    rw [heq, abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left hu' hs.le
  · have hInt := (hw.integrable_comp hi).const_mul (Real.sqrt δ)
    change (∫⁻ w, ENNReal.ofReal (Real.sqrt δ * (unitMajorant ∘ W) w) ∂wienerMeasure) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hn), integral_const_mul,
      hw.integral_comp hi.aestronglyMeasurable, mul_comm]

end BCF
end
end

/- BcfTimes.Radius -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti Metric
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF

variable {N : ℕ}

/-- A future-increment radius satisfying both duration constraints. -/
theorem sweepRadius {c G β : ℝ} (hN : 2 ≤ N) (hc : 0 < c) (hG : 0 ≤ G) (hβ : 0 < β) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ δ : ℝ≥0, 0 < δ → δ ≤ 1 →
      ∃ R : PathSpace → ℝ, Measurable R ∧ (∀ w, 0 < R w) ∧
        (∀ w, (δ : ℝ) ≤ c * R w ^ 2 / (64 * (N : ℝ))) ∧
        (∀ (s : ℝ≥0) (w : PathSpace), ∀ v ∈ Icc s (s + δ),
          G * (δ : ℝ) + |(β • w) v - (β • w) s| ≤ c * R (futurePath s w) / 4) ∧
        (∫⁻ w, ENNReal.ofReal (R w) ∂wienerMeasure) ≤ K * ENNReal.ofReal (Real.sqrt δ) := by
  obtain ⟨H,hH,hmax⟩ := wienerMaxBound
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let A := 8 * Real.sqrt ((N : ℝ) / c) + 4 / c * G
  let B := 4 / c * β
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨ENNReal.ofReal (A + B * H), ENNReal.ofReal_ne_top, ?_⟩
  intro δ hd hd1
  obtain ⟨Z,hZ,hz,hub,hi⟩ := hmax δ hd hd1
  have hd' : 0 < (δ : ℝ) := hd
  have hd1' : (δ : ℝ) ≤ 1 := hd1
  have hs : (δ : ℝ) ≤ Real.sqrt δ := by
    nlinarith [Real.sq_sqrt hd'.le, Real.sqrt_nonneg (δ : ℝ)]
  let R := fun w => A * Real.sqrt δ + B * Z w
  have hR : ∀ w, 0 < R w := fun w =>
    add_pos_of_pos_of_nonneg (mul_pos hA (Real.sqrt_pos.mpr hd')) (mul_nonneg hB.le (hz w))
  refine ⟨R, measurable_const.add (measurable_const.mul hZ), hR, ?_, ?_, ?_⟩
  · intro w
    have hr : 8 * Real.sqrt ((N : ℝ) / c) * Real.sqrt δ ≤ R w := by
      exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (mul_nonneg (by positivity) hG)) (by positivity))
        (le_add_of_nonneg_right (mul_nonneg hB.le (hz w)))
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = c * (8 * Real.sqrt ((N : ℝ) / c) * Real.sqrt δ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hd'.le, Real.sq_sqrt (by positivity)]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) hc.le
  · intro s w v hv
    have hsub : v - s ≤ δ := tsub_le_iff_right.mpr ((add_comm s δ) ▸ hv.2)
    have hinc := hub (futurePath s w) (v - s) hsub
    change |w (s + (v - s)) - w s| ≤ _ at hinc
    rw [add_tsub_cancel_of_le hv.1] at hinc
    change G * _ + |β * w v - β * w s| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos hβ]
    have hmain : 4 / c * (G * (δ : ℝ) + β * |w v - w s|) ≤ R (futurePath s w) := by
      unfold R A B
      rw [add_mul, mul_add, ← mul_assoc, ← mul_assoc]
      exact add_le_add (le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hs (by positivity)))
        (mul_le_mul_of_nonneg_left hinc hB.le)
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hmain
    linarith
  · unfold R
    simp_rw [ENNReal.ofReal_add (mul_nonneg hA.le (Real.sqrt_nonneg _)) (mul_nonneg hB.le (hz _))]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    simp_rw [ENNReal.ofReal_mul hB.le]
    rw [lintegral_const_mul _ hZ.ennreal_ofReal]
    refine le_trans (add_le_add le_rfl (mul_le_mul_right hi _)) ?_
    rw [← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end BCF
end
end

/- BcfTimes.Estimate -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti Metric
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF

variable {N : ℕ}

private theorem measurableFrontDistance {ψ : Field N} (hψ : NormData ψ)
    {S : FlowMap N} (hs : Continuous S) (β : ℝ) (s : ℝ≥0) (x : X N) :
    Measurable (fun w : PathSpace => ed (polar ψ) {y | S (β • w) (y,s) = 0} x) := by
  apply measurable_of_Iic
  intro r
  by_cases hr : r = ∞
  · simp [hr]
  have hscaled : Continuous (fun w : PathSpace => β • w) :=
    (show Continuous (fun _ : PathSpace => β) from continuous_const).smul continuous_id
  have h := measurableFrontTube hψ.polar_norm (fun w : PathSpace => fun y => S (β • w) (y,s))
    (fun w => (S (β • w)).continuous.comp (continuous_id.prodMk continuous_const))
    (fun y => (ContinuousMap.measurable_eval (y,s)).comp
      (hs.comp hscaled).measurable)
    x r.toReal ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_toReal hr] at h
  exact h

/-- Uniform hitting estimate on a short interval, with the *same* solution map
as in the whole-front theorem. The radius is random, the initial time is fixed. -/
theorem sweepProbability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Ω → PathSpace}
    (hm : StronglyMeasurable W) (hw : HasLaw W wienerMeasure μ) (h0 : ∀ ω, W ω 0 = 0)
    {φ ψ : Field N} {g : Force N} {E : Set (X N)} {β : ℝ} {J : Solver N} {S : FlowMap N}
    (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ)
    (hg : LocalForce (polar ψ) g) (he : Initial (polar ψ) E) (hβ : 0 < β)
    (hs : Continuous S)
    (hl : ∀ w : PathSpace, GoodPath w →
      HasLimit (polar ψ) J g (sd (polar ψ) E) w (S w))
    (hf : ∀ (M G : ℝ) (s : ℝ≥0), 0 < s → 0 ≤ M →
      (∀ᵐ t ∂(volume.restrict (Icc 0 (s : ℝ))), Bounds (polar ψ) g G M t) →
      FrontAt μ ψ (β * cWeight M s) (fun ω x => S (β • W ω) (x,s)))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ s ∈ Icc a b, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : X N,
      μ {ω | ∃ t ∈ Icc s.toNNReal (s.toNNReal + δ.toNNReal), S (β • W ω) (x,t) = 0} ≤
        K * ENNReal.ofReal (Real.sqrt δ) := by
  have hb : 0 < b + 1 := by linarith
  obtain ⟨G,M,hG,hM,hbounds⟩ := hg.2 (b + 1) hb
  obtain ⟨c,C,hc,hC,hcomp⟩ := polarComparison hφ hψ
  obtain ⟨K,hK,hrad⟩ := sweepRadius hN hc hG hβ
  obtain ⟨L,hL,hlin⟩ := uniformFrontBound (μ := μ) (ψ := ψ) hβ hM
    (Real.toNNReal_pos.mpr ha)
  have hσ := hψ.polar_norm
  obtain ⟨_,hsd⟩ := sd_lip hσ he.1
  have hgood (w : PathSpace) (hz : w 0 = 0) : GoodPath (β • w : PathSpace) :=
    ⟨(β • w : PathSpace).continuous, by simp [hz]⟩
  have hfull (ω : Ω) := hl _ (hgood (W ω) (h0 ω))
  refine ⟨L * (ENNReal.ofReal C * K), ENNReal.mul_ne_top hL
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK), ?_⟩
  intro t ht d hd hd1 x
  let s := t.toNNReal
  let δ := d.toNNReal
  have ht0 := ha.trans_le ht.1
  have hs0 : 0 < s := Real.toNNReal_pos.mpr ht0
  have hδ : 0 < δ := Real.toNNReal_pos.mpr hd
  have hsc : (s : ℝ) = t := Real.coe_toNNReal _ ht0.le
  have hδc : (δ : ℝ) = d := Real.coe_toNNReal _ hd.le
  have hbs : (s : ℝ) ≤ b := hsc.trans_le ht.2
  have hfin : (s : ℝ) + (δ : ℝ) ≤ b + 1 := add_le_add hbs (hδc.trans_le hd1)
  have hfr := hf M G s hs0 hM (ae_mono (Measure.restrict_mono_set volume
    (Icc_subset_Icc le_rfl (show (s : ℝ) ≤ b + 1 by linarith))) hbounds)
  obtain ⟨R,hmR,hR,htime,hinc,hint⟩ := hrad δ hδ
    (show (δ : ℝ) ≤ 1 from hδc.trans_le hd1)
  let D := fun w : PathSpace => ed (polar ψ) {y | S (β • w) (y,s) = 0} x
  have hcausal (ω : Ω) : D (pastPath s (W ω)) = D (W ω) := by
    have hz : pastPath s (W ω) 0 = 0 := by simp [pastPath, h0]
    have heq : ∀ y, S (β • pastPath s (W ω)) (y,s) = S (β • W ω) (y,s) := by
      intro y
      apply HasLimit.causal hN hφ hσ hj h₂ hg hsd.continuous continuous_id monotone_id rfl
        (sd_lipschitz hσ hσ.continuous he.1) (hgood _ hz) (hgood _ (h0 ω))
        (hl _ (hgood _ hz)) (hfull ω) (y,s)
      intro u hu
      change β * W ω (min s u) = β * W ω u
      rw [min_eq_right hu]
    unfold D
    simp_rw [heq]
  have hbd (r : ℝ) (hr : 0 ≤ r) :
      μ {ω | D (pastPath s (W ω)) ≤ ENNReal.ofReal r} ≤ L * ENNReal.ofReal r := by
    simp_rw [hcausal]
    exact hlin s (Real.toNNReal_mono ht.1) _ hfr x r hr
  have hcond := randomTube (R := fun w => C * R w) hm.measurable hw s
    (measurableFrontDistance hψ hs β s x) hbd
    (measurable_const.mul hmR : Measurable (fun w => C * R w))
    (fun w => (mul_pos hC (hR w)).le)
  refine le_trans (measure_mono ?_) (hcond.trans ?_)
  · intro ω hhit
    change D (pastPath s (W ω)) ≤ ENNReal.ofReal (C * R (futurePath s (W ω)))
    rw [hcausal]
    have hrange := rangePersists hN hφ hσ hj h₂ hg hc (fun y => (hcomp y).1)
      hsd.continuous (hfull ω)
    exact sweptInclusion hφ.polar_norm hσ hc hC (fun y => (hcomp y).2)
      (S (β • W ω)).continuous hrange hb hG hM hbounds (hR _) hδ hfin
      (htime _) (hinc s (W ω)) x hhit
  · change L * (∫⁻ w, ENNReal.ofReal (C * R w) ∂wienerMeasure) ≤ _
    simp_rw [ENNReal.ofReal_mul hC.le]
    rw [lintegral_const_mul _ hmR.ennreal_ofReal, mul_assoc L, mul_assoc (ENNReal.ofReal C)]
    rw [hδc] at hint
    exact mul_le_mul_right (mul_le_mul_right hint _) _

end BCF
end
end

/- BcfTimes.Cover -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCF

/-- Every mesh point lies in the prescribed compact interval. The last cell may
extend to the right of that interval, so even the right endpoint is covered. -/
private theorem halfGrid {a b δ : ℝ} (ha : 0 < a) (hab : a < b)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ (m : ℕ) (s : Fin m → ℝ), (∀ i, s i ∈ Icc a b) ∧
      (∀ t ∈ Icc a b, ∃ i, t ∈ Icc (s i) (s i + δ)) ∧ (m : ℝ) * δ ≤ b + 1 := by
  have aux {x : ℝ} (hx : a ≤ x) : (⌊(x - a) / δ⌋₊ : ℝ) * δ ≤ x - a :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx) hδ.le))
  refine ⟨⌊(b - a) / δ⌋₊ + 1, fun i => a + (i.val : ℝ) * δ, ?_, ?_, ?_⟩
  · intro i
    have hi : (i.val : ℝ) ≤ (⌊(b - a) / δ⌋₊ : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
    exact ⟨le_add_of_nonneg_right (by positivity), by
      linarith [(mul_le_mul_of_nonneg_right hi hδ.le).trans (aux hab.le)]⟩
  · intro t ht
    have hi : ⌊(t - a) / δ⌋₊ ≤ ⌊(b - a) / δ⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right ht.2 a) hδ.le)
    refine ⟨⟨_, Nat.lt_succ_of_le hi⟩, ?_⟩
    change a + (⌊(t - a) / δ⌋₊ : ℝ) * δ ≤ t ∧
      t ≤ a + (⌊(t - a) / δ⌋₊ : ℝ) * δ + δ
    exact ⟨by linarith [aux ht.1], by
      linarith [(div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((t - a) / δ))]⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith [aux hab.le]

private theorem halfFatou {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ≥0∞} (hm : ∀ n, Measurable (f n))
    {K : ℝ≥0∞} (hK : K ≠ ∞) (hb : ∀ n, (∫⁻ ω, f n ω ∂μ) ≤ K) :
    ∀ᵐ ω ∂μ, liminf (fun n => f n ω) atTop < ∞ := by
  apply ae_lt_top (Measurable.liminf hm)
  refine ne_of_lt (lt_of_le_of_lt (lintegral_liminf_le hm) ?_)
  calc
    _ ≤ liminf (fun _ : ℕ => K) atTop := liminf_le_liminf (Eventually.of_forall hb)
    _ < ∞ := by rw [liminf_const]; exact lt_top_iff_ne_top.mpr hK

private theorem halfGridIntegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {W : Fin m → Ω → ℝ≥0∞} (hm : ∀ i, Measurable (W i))
    {C : ℝ≥0∞} {δ b : ℝ} (hδ : 0 < δ) (hcard : (m : ℝ) * δ ≤ b + 1)
    (hb : ∀ i, (∫⁻ ω, W i ω ∂μ) ≤ C * ENNReal.ofReal (Real.sqrt δ)) (q : ℝ≥0∞) :
    (∫⁻ ω, ∑ i, ENNReal.ofReal (Real.sqrt δ) * q⁻¹ * W i ω ∂μ) ≤
      ENNReal.ofReal (b + 1) * (q⁻¹ * C) := by
  let r := ENNReal.ofReal (Real.sqrt δ)
  have he : r * r = ENNReal.ofReal δ := by
    unfold r
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hδ.le]
  rw [lintegral_finsetSum _ (f := fun i ω => r * q⁻¹ * W i ω)
    (fun i _ => (hm i).const_mul _)]
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal δ * (q⁻¹ * C)) ?_).trans ?_
  · intro i _
    rw [lintegral_const_mul _ (hm i)]
    calc
      _ ≤ r * q⁻¹ * (C * r) := mul_le_mul_right (hb i) _
      _ = r * r * (q⁻¹ * C) := by ac_rfl
      _ = _ := by rw [he]
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcard) _

/-- A random subset of a compact interval with measurable local tests of
expected size O(√δ) has almost surely finite Hausdorff 1/2-measure if every
cell it meets passes a fixed positive threshold. No measurability of the
random subset itself is needed. -/
theorem halfCover {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {D : Ω → Set ℝ} {V : ℝ → ℝ → Ω → ℝ≥0∞} {η C : ℝ≥0∞} (hη : 0 < η) (hC : C ≠ ∞)
    (hmeas : ∀ s ∈ Icc a b, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Measurable (V s δ))
    (hbound : ∀ s ∈ Icc a b, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∫⁻ ω, V s δ ω ∂μ) ≤ C * ENNReal.ofReal (Real.sqrt δ))
    (hcov : ∀ ω, ∀ t ∈ D ω, t ∈ Icc a b ∧
      ∀ s ∈ Icc a b, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → t ∈ Icc s (s + δ) → η ≤ V s δ ω) :
    ∀ᵐ ω ∂μ, μH[(1 / 2 : ℝ)] (D ω) < ∞ := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hu (n : ℕ) : δ n ≤ 1 :=
    div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hz : Tendsto (fun n => ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose m s hs using fun n => halfGrid ha hab (hp n) (hu n)
  let W (n : ℕ) (i : Fin (m n)) := V (s n i) (δ n)
  have hm (n : ℕ) (i : Fin (m n)) : Measurable (W n i) :=
    hmeas _ ((hs n).1 i) _ (hp n) (hu n)
  -- A finite positive lower threshold also handles η = ∞.
  let q := min η 1
  have hq : q ≠ 0 := (lt_min hη zero_lt_one).ne'
  have hq' : q ≠ ∞ := (lt_of_le_of_lt (min_le_right η _) ENNReal.one_lt_top).ne
  let r (n : ℕ) := ENNReal.ofReal (Real.sqrt (δ n))
  let f (n : ℕ) (ω : Ω) := ∑ i, r n * q⁻¹ * W n i ω
  have hf (n : ℕ) : Measurable (f n) :=
    Finset.measurable_fun_sum _ (f := fun i ω => r n * q⁻¹ * W n i ω)
      fun i _ => (hm n i).const_mul _
  have hb (n : ℕ) : (∫⁻ ω, f n ω ∂μ) ≤ ENNReal.ofReal (b + 1) * (q⁻¹ * C) :=
    halfGridIntegral (hm n) (hp n) (hs n).2.2
      (fun i => hbound _ ((hs n).1 i) _ (hp n) (hu n)) q
  have hK := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := b + 1))
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hq) hC)
  filter_upwards [halfFatou hf hK hb] with ω hω
  let U (n : ℕ) (i : Fin (m n)) : Set ℝ :=
    if η ≤ W n i ω then Icc (s n i) (s n i + δ n) else ∅
  have hd (n : ℕ) (i : Fin (m n)) : Metric.ediam (U n i) ≤ ENNReal.ofReal (δ n) := by
    unfold U
    split
    · rw [Real.ediam_Icc, add_sub_cancel_left]
    · rw [Metric.ediam_empty]
      exact bot_le
  have hc (n : ℕ) : D ω ⊆ ⋃ i, U n i := by
    intro t ht
    obtain ⟨ht', hcell⟩ := hcov ω t ht
    obtain ⟨i, hi⟩ := (hs n).2.1 t ht'
    have h : η ≤ W n i ω := hcell _ ((hs n).1 i) _ (hp n) (hu n) hi
    refine mem_iUnion.mpr ⟨i, ?_⟩
    unfold U
    rwa [ite_eq_left h]
  refine lt_of_le_of_lt ((Measure.hausdorffMeasure_le_liminf_sum (1 / 2 : ℝ)
    (D ω) _ hz U (Eventually.of_forall hd) (Eventually.of_forall hc)).trans ?_) hω
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  unfold f
  refine Finset.sum_le_sum fun i _ => ?_
  unfold U
  by_cases hi : η ≤ W n i ω
  · rw [ite_eq_left hi, Real.ediam_Icc, add_sub_cancel_left, ENNReal.ofReal_rpow_of_nonneg
      (hp n).le (by norm_num), ← Real.sqrt_eq_rpow]
    have hqi : q ≤ W n i ω := (min_le_left _ _).trans hi
    calc
      r n = r n * q⁻¹ * q := by rw [mul_assoc, ENNReal.inv_mul_cancel hq hq', mul_one]
      _ ≤ _ := mul_le_mul_right hqi _
  · rw [ite_eq_right hi, Metric.ediam_empty, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact bot_le

end BCF
end
end

/- BcfTimes.Volume -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti Metric
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF

variable {N : ℕ}

theorem localFromSweep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → C(Y N, ℝ)} (hm : StronglyMeasurable U)
    {a b η : ℝ} (ha : 0 < a) (hab : a < b) (hη : 0 < η)
    {Q : Set (X N)} (hQ : IsCompact Q)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hp : ∀ s ∈ Icc a b, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : X N,
      μ {ω | ∃ t ∈ Icc s.toNNReal (s.toNNReal + δ.toNNReal), U ω (x,t) = 0} ≤
        K * ENNReal.ofReal (Real.sqrt δ)) :
    ∀ᵐ ω ∂μ, μH[(1 / 2 : ℝ)] (timesIn (U ω) Q a b η) < ∞ := by
  let A (s δ : ℝ) : Set (Ω × X N) :=
    {z | ∃ t ∈ Icc s.toNNReal (s.toNNReal + δ.toNNReal), U z.1 (z.2,t) = 0}
  have hA (s δ : ℝ) : MeasurableSet (A s δ) :=
    measurableSwept hm s.toNNReal δ.toNNReal
  let ν : Measure (X N) := volume.restrict Q
  let V (s δ : ℝ) (ω : Ω) := ν (Prod.mk ω ⁻¹' A s δ)
  refine halfCover (μ := μ) ha hab (D := fun ω => timesIn (U ω) Q a b η)
    (V := V) (C := volume Q * K) (ENNReal.ofReal_pos.mpr hη)
    (ENNReal.mul_ne_top hQ.measure_lt_top.ne hK) ?_ ?_ ?_
  · intro s _ δ _ _
    exact measurable_measure_prodMk_left (ν := ν) (hA s δ)
  · intro s hs δ hd hu
    change (∫⁻ ω, ν (Prod.mk ω ⁻¹' A s δ) ∂μ) ≤ _
    rw [← Measure.prod_apply (hA s δ), Measure.prod_apply_symm (hA s δ)]
    calc
      _ ≤ ∫⁻ _ : X N, K * ENNReal.ofReal (Real.sqrt δ) ∂ν :=
        lintegral_mono fun x => hp s hs δ hd hu x
      _ = _ := by
        rw [lintegral_const, show ν univ = volume Q from Measure.restrict_apply_univ Q]
        ac_rfl
  · intro ω t ht
    refine ⟨ht.1, ?_⟩
    intro s hs δ hd _ hts
    refine ht.2.trans ?_
    unfold V ν
    rw [Measure.restrict_apply' hQ.measurableSet]
    apply measure_mono
    intro x hx
    have hu : t.toNNReal ≤ s.toNNReal + δ.toNNReal := by
      rw [← Real.toNNReal_add (ha.le.trans hs.1) hd.le]
      exact Real.toNNReal_mono hts.2
    exact ⟨⟨t.toNNReal, ⟨Real.toNNReal_mono hts.1, hu⟩, hx.2⟩, hx.1⟩

end BCF
end
end

/- BcfTimes.Dimension -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti Metric
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF

variable {N : ℕ}

/-- A common countable exhaustion suffices for all sample paths.
The lower time cutoff and the local volume threshold can tend to zero together. -/
theorem dimensionFromLocal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → C(Y N, ℝ)}
    (hloc : ∀ Q : Set (X N), IsCompact Q → ∀ a b η : ℝ, 0 < a → a < b → 0 < η →
      ∀ᵐ ω ∂μ, μH[(1 / 2 : ℝ)] (timesIn (U ω) Q a b η) < ∞) :
    ∀ᵐ ω ∂μ, dimH (positiveTimes (U ω)) ≤ 1 / 2 := by
  let Q (n : ℕ) := closedBall (0 : X N) (n : ℝ)
  let a (m : ℕ) := 1 / ((m : ℝ) + 1)
  have ha (m : ℕ) : 0 < a m := by unfold a; positivity
  let E (ω : Ω) (i : ℕ × ℕ × ℕ) :=
    timesIn (U ω) (Q i.1) (a i.2.1) (a i.2.1 + ((i.2.2 : ℝ) + 1)) (a i.2.1)
  have hfin : ∀ᵐ ω ∂μ, ∀ i, μH[(1 / 2 : ℝ)] (E ω i) < ∞ := by
    refine ae_all_iff.mpr fun ⟨n, m, k⟩ => ?_
    exact hloc (Q n) (isCompact_closedBall _ _) (a m) (a m + ((k : ℝ) + 1)) (a m)
      (ha m) (lt_add_of_pos_right _ (by positivity)) (ha m)
  filter_upwards [hfin] with ω hω
  have hsub : positiveTimes (U ω) ⊆ ⋃ i, E ω i := by
    rintro t ⟨ht, hv⟩
    rw [← univ_inter {x | U ω (x,t.toNNReal) = 0},
      ← Metric.iUnion_closedBall_nat (0 : X N), iUnion_inter] at hv
    obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hv.ne'
    obtain ⟨r, hr, hrn⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hn
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt
      (lt_min ht (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr)))
    obtain ⟨hmt, hmr⟩ := lt_min_iff.mp hm
    obtain ⟨k, hk⟩ := exists_nat_ge t
    have hu : t ≤ a m + ((k : ℝ) + 1) :=
      (hk.trans (le_add_of_nonneg_right zero_le_one)).trans (le_add_of_nonneg_left (ha m).le)
    exact mem_iUnion.mpr ⟨(n, m, k), ⟨hmt.le, hu⟩, (ENNReal.ofReal_le_coe.mpr hmr.le).trans hrn.le⟩
  apply (dimH_mono hsub).trans
  rw [dimH_iUnion]
  refine iSup_le fun i => ?_
  have h : μH[((1 / 2 : ℝ≥0) : ℝ)] (E ω i) ≠ ∞ := by
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_two] using (hω i).ne
  simpa only [ENNReal.coe_div', ENNReal.coe_one, ENNReal.coe_two] using
    dimH_le_of_hausdorffMeasure_ne_top (d := 1 / 2) h

end BCF
end
end

/- BcfTimes.Theorem14 -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti Metric
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF

variable {N : ℕ}

/-- Times of positive front volume. The local statement holds for all
deterministic compact sets, including bounded closed boxes. -/
theorem theorem14 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {φ ψ : Field N} {g : Force N} {E : Set (X N)} {β : ℝ}
    (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (h₁ : CMNP.existsLip φ) (h₂ : CMNP.compare φ) (hcv : CMNP.converges φ ψ)
    (hg : LocalForce (polar ψ) g) (he : Initial (polar ψ) E) (hβ : 0 < β) :
    ∃ W : Ω → PathSpace, StronglyMeasurable W ∧ HasLaw W wienerMeasure μ ∧
    (∀ ω, W ω 0 = 0) ∧ (∀ᵐ ω ∂μ, ∀ s, W ω s = B s ω) ∧
    (∃ J, IsSolver φ J) ∧ ∀ J, IsSolver φ J →
    ∃ S : FlowMap N, Continuous S ∧
      (∀ w : PathSpace, GoodPath w →
        HasLimit (polar ψ) J g (sd (polar ψ) E) w (S w)) ∧
      (∀ᵐ ω ∂μ, dimH (positiveTimes (S (β • W ω))) ≤ 1 / 2) ∧
      ∀ Q : Set (X N), IsCompact Q → ∀ a b η : ℝ, 0 < a → a < b → 0 < η →
        ∀ᵐ ω ∂μ, μH[(1 / 2 : ℝ)] (timesIn (S (β • W ω)) Q a b η) < ∞ := by
  obtain ⟨W,hm,hw,h0,hi,hex,hsol⟩ := theorem13 hB hN hφ hψ h₁ h₂ hcv hg he
  refine ⟨W,hm,hw,h0,hi,hex,?_⟩
  intro J hj
  obtain ⟨S,hs,hl,hfront⟩ := hsol J hj
  let U := fun ω => S (β • W ω)
  have hU : StronglyMeasurable U := hs.comp_stronglyMeasurable (hm.const_smul β)
  have hloc : ∀ Q : Set (X N), IsCompact Q → ∀ a b η : ℝ, 0 < a → a < b → 0 < η →
      ∀ᵐ ω ∂μ, μH[(1 / 2 : ℝ)] (timesIn (U ω) Q a b η) < ∞ := by
    intro Q hQ a b η ha hab hη
    obtain ⟨K,hK,hp⟩ := sweepProbability hm hw h0 hN hφ hψ hj h₂ hg he hβ hs hl
      (fun M G s hpos hM hb => (hfront β M G s hβ hpos hM hb).1) ha hab
    exact localFromSweep hU ha hab hη hQ hK hp
  exact ⟨S,hs,hl,dimensionFromLocal (U := U) hloc,hloc⟩

end BCF
end
end
