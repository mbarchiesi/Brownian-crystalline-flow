module

public import Proof.Evolution
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
public import TauCeti.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.MeasureTheory.Function.Lp.Norm
public import TauCeti.MeasureTheory.Integral.Measurable
public import TauCeti.MeasureTheory.Measure.Regular
public import TauCeti.Probability.HasLaw
public import TauCeti.Probability.Moments.Covariance.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import TauCeti.Analysis.BoundedVariation.BlowUp
public import TauCeti.Analysis.BoundedVariation.Countable
public import TauCeti.Analysis.BoundedVariation.DeGiorgi
public import TauCeti.Analysis.BoundedVariation.LevelSurface
public import TauCeti.Analysis.BoundedVariation.Rectifiable
public import TauCeti.Probability.BrownianMotion.Integral.Wiener
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile

@[expose] public section

/- BrownianCrystallineFlow.Probability.Transfer -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

theorem brownianTubeTransfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) :
    ∃ W : Ω → C(ℝ≥0, ℝ), StronglyMeasurable W ∧
      (∀ ξ, GoodPath (W ξ)) ∧ (∀ᵐ ξ ∂μ, ∀ t, W ξ t = B t ξ) ∧
      ∃ p : ℝ≥0∞, 0 < p ∧ p ≤ 1 ∧ ∀ r : ℝ≥0, 0 < r →
        ∀ d : ℝ, (d = K ∨ d = -K) → ∀ A : Set C(ℝ≥0, ℝ), MeasurableSet A →
        μ (W ⁻¹' (linearTube β d r ∩ futurePath (r^2) ⁻¹' A)) =
          p * μ (W ⁻¹' (futurePath (r^2) ⁻¹' A)) := by
  obtain ⟨W,hm,h0,_,hi,hw⟩ := wienerTransfer hB
  have heq : μ.map W = TauCeti.wienerMeasure :=
    TauCeti.eq_wienerMeasure_iff_isBrownianReal.mpr hw
  obtain ⟨p,hp,hprob⟩ := linearTubeProbability (K := K) hβ
  refine ⟨W,hm,fun ξ => ⟨(W ξ).continuous,h0 ξ⟩,hi,p,hp,?_,?_⟩
  · rw [← (hprob 1 one_pos).1]
    exact prob_le_one
  intro r hr d hd A hA
  have hmass : TauCeti.wienerMeasure (linearTube β d r) = p := by
    rcases hd with rfl | rfl
    · exact (hprob r hr).1
    · exact (hprob r hr).2
  have hf := (measurable_futurePath (r^2)) hA
  rw [← Measure.map_apply hm.measurable ((measurableSet_linearTube _ _ _).inter hf),
    ← Measure.map_apply hm.measurable hf, heq,
    measure_linearTube_inter_preimage_futurePath β d r hA, hmass,
    ← Measure.map_apply (measurable_futurePath _) hA, map_futurePath]

end BCF
end
end

/- BrownianCrystallineFlow.SignalOrder -/
section
open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF

variable {N : ℕ} {σ φ f : Field N} {J : Solver N} {g : Force N} {w v : Signal}
    {h T G M : ℝ} {m : ℕ} {ω : ℝ → ℝ}

theorem weightedSignal_div (b : Signal) (hh : 0 < h) (hM : 0 ≤ M) (m : ℕ) :
    weightedSignal b h M m / (1 + M * h) ^ m =
      ∑ j ∈ Finset.range m, (1 + M * h)⁻¹ ^ (m - j) *
        (b (((j : ℝ) + 1) * h).toNNReal - b ((j : ℝ) * h).toNNReal) := by
  have hμ : 0 < 1 + M * h := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hM hh.le)
  rw [weightedSignal, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.cast_succ, inv_pow_sub₀ hμ.ne' (Finset.mem_range.mp hj).le, div_eq_mul_inv]
  ring

theorem weightedSignalUnit (b : Signal) (h : ℝ) (m : ℕ) :
    weightedSignal b h 0 m = b ((m : ℝ) * h).toNNReal - b 0 := by
  let a (j : ℕ) := b ((j : ℝ) * h).toNNReal
  simpa only [weightedSignal, a, zero_mul, add_zero, Nat.cast_zero, Real.toNNReal_zero]
    using weightedIncrementUnit a m

theorem gridDiscreteOrder (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h)
    (hf : Continuous f) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hm : (m : ℝ) * h ≤ T)
    (hinc : ∀ j < m, (w - v) ((j : ℝ) * h).toNNReal < (w - v) (((j : ℝ) + 1) * h).toNNReal)
    (x y : X N) (hxy : σ (x - y) < weightedSignal (w - v) h M m / (1 + M * h) ^ m) :
    gridValue σ J g f v h y m ≤ gridValue σ J g f w h x m := by
  have hμ : 1 ≤ 1 + M * h := le_add_of_nonneg_right (mul_nonneg hM hh.le)
  let b (i : ℕ) := (w - v) ((i : ℝ) * h).toNNReal
  have hp (k : ℕ) (hk : 0 < k) (hkm : k ≤ m) : 0 < 0 + weightedSignal (w - v) h M k := by
    rw [zero_add]
    refine weightedIncrementPos (b := b) hμ hk ?_
    intro i hi
    simpa only [b, Nat.cast_succ] using hinc i (hi.trans_le hkm)
  refine sub_nonpos.mp (gridGapOrder hN hφ hσ hj h₂ hg hh hf hM hb hm
    (Or.inr ⟨rfl, rfl⟩) hp x y ?_)
  rwa [zero_add]

theorem discreteOrder (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h)
    (hf : Continuous f) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hm : (m : ℝ) * h ≤ T)
    (hinc : StrictMonoOn (w - v) (Icc 0 ((m : ℝ) * h).toNNReal))
    (x y : X N) (hxy : σ (x - y) < ∑ j ∈ Finset.range m, (1 + M * h)⁻¹ ^ (m - j) *
      ((w - v) (((j : ℝ) + 1) * h).toNNReal - (w - v) ((j : ℝ) * h).toNNReal)) :
    sInf (levels σ J g f v h (y, ((m : ℝ) * h).toNNReal)) ≤
      sInf (levels σ J g f w h (x, ((m : ℝ) * h).toNNReal)) := by
  have hnode (j : ℕ) (hj : j ≤ m) :
      ((j : ℝ) * h).toNNReal ∈ Icc 0 ((m : ℝ) * h).toNNReal :=
    ⟨zero_le, Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh.le)⟩
  have hstep (j : ℕ) (hj : j < m) :
      (w - v) ((j : ℝ) * h).toNNReal < (w - v) (((j : ℝ) + 1) * h).toNNReal := by
    rw [← Nat.cast_succ]
    refine hinc (hnode j hj.le) (hnode (j+1) hj) ?_
    exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hh.le)).2
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self j)) hh)
  have he : ⌊(((m : ℝ) * h).toNNReal : ℝ) / h⌋₊ = m := by
    rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hh.le),
      mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
  simp only [levels, he]
  exact gridDiscreteOrder hN hφ hσ hj h₂ hg hh hf hM hb hm hstep x y
    (by rwa [weightedSignal_div _ hh hM])

theorem spaceModulus (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h)
    (hf : Continuous f) (hω : Continuous ω) (hmono : Monotone ω) (hzero : ω 0 = 0)
    (hmod : ∀ x y, |f x - f y| ≤ ω (σ (x - y))) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (w : Signal) (x y : X N) (t : ℝ≥0) (ht : (t : ℝ) ≤ T) :
    |sInf (levels σ J g f w h (x, t)) - sInf (levels σ J g f w h (y, t))| ≤
      ω (Real.exp (M * (t : ℝ)) * σ (x - y)) := by
  let m := ⌊(t : ℝ) / h⌋₊
  have hmt : (m : ℝ) * h ≤ t :=
    (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg t.coe_nonneg hh.le))
  have hgrowth := discreteGrowthBound hM hh hmt
  have hμ : 0 < 1 + M * h := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hM hh.le)
  have hz (k : ℕ) : weightedSignal (w - w) h M k = 0 := by
    simp [weightedSignal]
  have lower (u z : X N) :
      gridValue σ J g f w h z m - gridValue σ J g f w h u m ≤
        ω (Real.exp (M * (t : ℝ)) * σ (u - z)) := by
    let A := Real.exp (M * (t : ℝ)) * σ (u - z)
    have hlim : Tendsto ω (𝓝[>] A) (𝓝 (ω A)) := hω.continuousWithinAt
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    change A < r at hr
    have hr0 : 0 < r := (mul_nonneg (Real.exp_pos _).le (hσ.1 _)).trans_lt hr
    refine gridModulusOrder (w := w) (v := w) hN hφ hσ hj h₂ hg hh hf hmono hzero hmod
      hM hb (hmt.trans ht) hr0.le ?_ u z ?_
    · intro k _ _
      rwa [hz, add_zero]
    · rw [hz, add_zero, lt_div_iff₀ (pow_pos hμ m), mul_comm]
      exact (mul_le_mul_of_nonneg_right hgrowth (hσ.1 _)).trans_lt hr
  have he : σ (y - x) = σ (x - y) := by
    simpa only [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] using hσ.2.2.1 (-1) (x - y)
  have hu := lower y x
  rw [he] at hu
  exact abs_sub_le_iff.mpr ⟨hu, lower x y⟩

end BCF
end
end

/- BrownianCrystallineFlow.LimitLaws -/
section
open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF

variable {N : ℕ} {σ φ f f₁ f₂ : Field N} {J : Solver N} {g : Force N} {w v : Signal}
    {T G M K c : ℝ} {ω : ℝ → ℝ} {U V L R : Y N → ℝ}

theorem HasLimit.atPoint (hu : HasLimit σ J g f w U) (p : Y N) :
    Tendsto (fun h => sInf (levels σ J g f w h p)) (𝓝[>] 0) (𝓝 (U p)) := by
  exact hu.2.tendsto_comp (x := p) hu.1.continuousAt tendsto_const_nhds

theorem HasLimit.signalEstimate (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g)
    (hf : Continuous f) (hω : Continuous ω) (hmono : Monotone ω) (hzero : ω 0 = 0)
    (hmod : ∀ x y, |f x - f y| ≤ ω (σ (x - y))) (hw : GoodPath w) (hv : GoodPath v)
    (hM : 0 ≤ M) (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hK : 0 ≤ K) (hclose : ∀ s : ℝ≥0, (s : ℝ) ≤ T → |w s - v s| ≤ K)
    (hU : HasLimit σ J g f w U) (hV : HasLimit σ J g f v V) (p : Y N) (ht : (p.2 : ℝ) ≤ T) :
    |U p - V p| ≤ ω ((2 * Real.exp (M * T) - 1) * K) := by
  have hlim := (hU.atPoint p).sub (hV.atPoint p)
  refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hlim) ?_
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  exact BCF.signalEstimate hN hφ hσ hj h₂ hg hh hf hω hmono hzero hmod hw hv
    hM hb hK hclose p ht

theorem HasLimit.causal (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g)
    (hf : Continuous f) (hω : Continuous ω) (hmono : Monotone ω) (hzero : ω 0 = 0)
    (hmod : ∀ x y, |f x - f y| ≤ ω (σ (x - y))) (hw : GoodPath w) (hv : GoodPath v)
    (hU : HasLimit σ J g f w U) (hV : HasLimit σ J g f v V) (p : Y N)
    (heq : ∀ s : ℝ≥0, s ≤ p.2 → w s = v s) :
    U p = V p := by
  obtain ⟨x, t⟩ := p
  rcases t.coe_nonneg.eq_or_lt with ht | ht
  · have ht0 : t = 0 := NNReal.coe_eq_zero.mp ht.symm
    subst t
    exact (hU.trace x).trans (hV.trace x).symm
  obtain ⟨G, M, _, hM, hb⟩ := hg.2 t ht
  have hc : ∀ s : ℝ≥0, (s : ℝ) ≤ t → |w s - v s| ≤ (0 : ℝ) := by
    intro s hs
    rw [heq s (NNReal.coe_le_coe.mp hs), sub_self, abs_zero]
  have h := HasLimit.signalEstimate hN hφ hσ hj h₂ hg hf hω hmono hzero hmod hw hv
    hM hb le_rfl hc hU hV (x, t) le_rfl
  rw [mul_zero, hzero] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

theorem HasLimit.driftBounds (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hf : Continuous f)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hU : HasLimit σ J g f w U)
    (hL : HasLimit σ J 0 f (fun t => w t - G * (t : ℝ)) L)
    (hR : HasLimit σ J 0 f (fun t => w t + G * (t : ℝ)) R)
    (p : Y N) (ht : (p.2 : ℝ) ≤ T) :
    L p ≤ U p ∧ U p ≤ R p := by
  have H (h : ℝ) (hh : 0 < h) := driftBounds_of_continuous hN hφ hσ hj h₂ hg hh hf w hb p ht
  constructor
  · refine le_of_tendsto_of_tendsto (hL.atPoint p) (hU.atPoint p) ?_
    filter_upwards [eventually_mem_nhdsWithin] with h hh
    exact (H h hh).1
  · refine le_of_tendsto_of_tendsto (hU.atPoint p) (hR.atPoint p) ?_
    filter_upwards [eventually_mem_nhdsWithin] with h hh
    exact (H h hh).2

theorem HasLimit.levelOrder (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hle : f₁ ≤ f₂)
    (hU : HasLimit σ J g f₁ w U) (hV : HasLimit σ J g f₂ w V) (p : Y N) :
    U p ≤ V p := by
  refine le_of_tendsto_of_tendsto (hU.atPoint p) (hV.atPoint p) ?_
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  exact BCF.levelOrder hN hφ hσ hj h₂ hg hh hf₁ hf₂ hle w p

theorem HasLimit.levelAdd (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hf : Continuous f)
    (hU : HasLimit σ J g f w U) (hV : HasLimit σ J g (fun x => f x + c) w V) (p : Y N) :
    V p = U p + c := by
  refine tendsto_nhds_unique_of_eventuallyEq (hV.atPoint p)
    ((hU.atPoint p).add (tendsto_const_nhds (x := c))) ?_
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  exact BCF.levelAdd hN hφ hσ hj h₂ hg hh hf w c p

end BCF
end
end

/- BcfGeometry.Terms -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

def hWeight (M : ℝ) (t s : ℝ≥0) : ℝ :=
  (∫ u in (0 : ℝ)..((min s t : ℝ≥0) : ℝ), mWeight M t u) / cWeight M t

def HasIncrements (b : Signal) (d : ℝ → ℝ) (t : ℝ≥0) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ (t : ℝ) →
    b v.toNNReal - b u.toNNReal = ∫ s in u..v, d s

def OrderedAt (σ : Field N) (k : ℝ) (V : ℝ → Field N) : Prop :=
  ∀ a b : ℝ, b < a → ∀ x y, σ (x-y) < k*(a-b) → V b y ≤ V a x

def cut (P : ℝ → Prop) : EReal := ⨆ a : ℝ, ⨆ _ : P a, (a : EReal)
def qNeg (V : ℝ → Field N) (x : X N) := cut (fun a => V a x < 0)
def qNonpos (V : ℝ → Field N) (x : X N) := cut (fun a => V a x ≤ 0)

def PhaseCuts (σ : Field N) (k : ℝ) (V : ℝ → Field N) : Prop :=
  CutCases σ k (qNeg V) ∧ CutCases σ k (qNonpos V) ∧ qNeg V ≤ qNonpos V ∧
    ∀ a x, (V a x < 0 ↔ (a : EReal) < qNeg V x) ∧
      (V a x ≤ 0 ↔ (a : EReal) ≤ qNonpos V x)

end BCF
end
end

/- BcfGeometry.Discount -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}
variable {σ φ f : Field N} {J : Solver N} {g : Force N} {w v : Signal}
    {h T G M : ℝ} {n : ℕ} {t : ℝ≥0} {d : ℝ → ℝ} {U V : Y N → ℝ}

private theorem cellWeightLower (hh : 0 < h) (hM : 0 ≤ M) (hm : (n : ℝ)*h = (t : ℝ))
    {j : ℕ} (hj : j < n) {s : ℝ} (hs : s ≤ ((j : ℝ) + 1) * h) :
    Real.exp (-(M*h)) * mWeight M t s ≤ (1 + M*h)⁻¹ ^ (n-j) := by
  have hspan : ((n-j : ℕ) : ℝ) * h = (t : ℝ) - (j : ℝ) * h := by
    rw [Nat.cast_sub hj.le, sub_mul, hm]
  calc
    _ ≤ Real.exp (-(M * ((t : ℝ) - (j : ℝ) * h))) := by
      rw [mWeight, ← Real.exp_add, Real.exp_le_exp, ← neg_add, ← mul_add]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith only [hs]) hM)
    _ ≤ _ := by
      rw [Real.exp_neg, inv_pow]
      have hμ : 0 < 1 + M*h := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hM hh.le)
      exact inv_anti₀ (pow_pos hμ _) (discreteGrowthBound hM hh hspan.le)

theorem discountedLower {b : Signal} (hh : 0 < h) (hM : 0 ≤ M) (hm : (n : ℝ)*h = (t : ℝ))
    (hd : IntervalIntegrable d volume 0 (t : ℝ))
    (hn : ∀ s ∈ Ioo 0 (t : ℝ), 0 ≤ d s) (hinc : HasIncrements b d t) :
    Real.exp (-(M*h)) * (∫ s in (0 : ℝ)..(t : ℝ), mWeight M t s * d s) ≤
      weightedSignal b h M n / (1 + M*h)^n := by
  let a (j : ℕ) := (j : ℝ)*h
  have ha : Monotone a := fun _ _ hij =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh.le
  have ha₀ : a 0 = 0 := by simp [a]
  have haₙ : a n = (t : ℝ) := hm
  have hl (j : ℕ) : 0 ≤ a j := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hr (j : ℕ) (hj : j < n) : a (j+1) ≤ (t : ℝ) := (ha hj).trans_eq haₙ
  have hcell (j : ℕ) (hj : j < n) : IntervalIntegrable d volume (a j) (a (j+1)) := by
    apply hd.mono_set
    rw [uIcc_of_le (ha (Nat.le_succ j)), uIcc_of_le t.coe_nonneg]
    exact Icc_subset_Icc (hl j) (hr j hj)
  have hc : Continuous (mWeight M t) := by unfold mWeight; fun_prop
  have hint (j : ℕ) (hj : j < n) :
      IntervalIntegrable (fun s => mWeight M t s * d s) volume (a j) (a (j+1)) :=
    (hcell j hj).continuousOn_mul hc.continuousOn
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) hint
  rw [ha₀, haₙ] at hsum
  rw [← hsum, Finset.mul_sum, weightedSignal_div _ hh hM]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjn := Finset.mem_range.mp hj
  have hle := ha (Nat.le_succ j)
  rw [← Nat.cast_succ, hinc (a j) (a (j+1)) (hl j) hle (hr j hjn),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hle ((hint j hjn).const_mul _)
    ((hcell j hjn).const_mul _) fun s hs => ?_
  have hds := hn s ⟨(hl j).trans_lt hs.1, hs.2.trans_le (hr j hjn)⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (cellWeightLower hh hM hm hjn (by simpa only [a, Nat.cast_succ] using hs.2.le)) hds

theorem discountedOrder (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g)
    (hf : Continuous f) (hM : 0 ≤ M)
    (hb : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), Bounds σ g G M s)
    (ht : 0 < t) (htT : (t : ℝ) ≤ T) (hi : StrictMonoOn (w-v) (Icc 0 t))
    (hd : IntervalIntegrable d volume 0 (t : ℝ))
    (hn : ∀ s ∈ Ioo 0 (t : ℝ), 0 ≤ d s) (hinc : HasIncrements (w-v) d t)
    (hU : HasLimit σ J g f w U) (hV : HasLimit σ J g f v V) (x y : X N)
    (hxy : σ (x-y) < ∫ s in (0 : ℝ)..(t : ℝ), mWeight M t s * d s) :
    V (y,t) ≤ U (x,t) := by
  let step (m : ℕ) := (t : ℝ) / (m : ℝ)
  have hpos (m : ℕ) (hm : 0 < m) : 0 < step m :=
    div_pos (NNReal.coe_pos.mpr ht) (Nat.cast_pos.mpr hm)
  have hlim : Tendsto step atTop (𝓝 0) := tendsto_natCast_atTop_atTop.const_div_atTop _
  have hright : Tendsto step atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hlim, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm using hpos m hm
  let I := ∫ s in (0 : ℝ)..(t : ℝ), mWeight M t s * d s
  have hc : Continuous (fun r : ℝ => Real.exp (-(M*r)) * I) := by fun_prop
  have hweight : Tendsto (fun m => Real.exp (-(M * step m)) * I) atTop (𝓝 I) := by
    simpa only [Function.comp_def, mul_zero, neg_zero, Real.exp_zero, one_mul]
      using (hc.tendsto 0).comp hlim
  refine le_of_tendsto_of_tendsto ((hV.atPoint (y,t)).comp hright)
    ((hU.atPoint (x,t)).comp hright) ?_
  filter_upwards [eventually_gt_atTop 0, hweight.eventually (lt_mem_nhds hxy)] with m hm hlt
  have hh := hpos m hm
  have he : (m : ℝ) * step m = (t : ℝ) := mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne'
  have hgap := hlt.trans_le (discountedLower hh hM he hd hn hinc)
  rw [weightedSignal_div _ hh hM] at hgap
  have hgrid : ((m : ℝ) * step m).toNNReal = t := by rw [he, Real.toNNReal_coe]
  have horder := discreteOrder (w := w) (v := v) hN hφ hσ hj h₂ hg hh hf hM hb
    (he.trans_le htT) (by rwa [hgrid]) x y hgap
  rw [hgrid] at horder
  exact horder

end BCF
end
end

/- BcfGeometry.Weak -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}
variable {σ φ f : Field N} {J : Solver N} {g : Force N} {w v : Signal}
    {h T G M : ℝ} {n : ℕ} {t : ℝ≥0} {d : ℝ → ℝ} {U V : Y N → ℝ}

theorem weakOrder (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g)
    (hf : Continuous f) (hM : 0 ≤ M)
    (hb : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), Bounds σ g G M s)
    (ht : 0 < t) (htT : (t : ℝ) ≤ T) (hi : StrictMonoOn (w-v) (Icc 0 t))
    (hac : AbsolutelyContinuousOnInterval (fun s : ℝ => (w-v) s.toNNReal) 0 (t : ℝ))
    (hU : HasLimit σ J g f w U) (hV : HasLimit σ J g f v V) (x y : X N)
    (hxy : σ (x-y) < ∫ s in (0 : ℝ)..(t : ℝ), mWeight M t s *
      deriv (fun u : ℝ => (w-v) u.toNNReal) s) :
    V (y,t) ≤ U (x,t) := by
  let B : ℝ → ℝ := fun s => (w-v) s.toNNReal
  have hmono : MonotoneOn B (Icc 0 (t : ℝ)) := by
    intro a ha b hb' hab
    exact hi.monotoneOn ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr ha.2⟩
      ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hb'.2⟩ (Real.toNNReal_le_toNNReal hab)
  have hn (s : ℝ) (hs : s ∈ Ioo 0 (t : ℝ)) : 0 ≤ deriv B s := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
    exact hmono.derivWithin_nonneg
  have hinc : HasIncrements (w-v) (deriv B) t := by
    intro a b ha hab hbt
    have hsub : uIcc a b ⊆ uIcc 0 (t : ℝ) := by
      rw [uIcc_of_le hab, uIcc_of_le t.coe_nonneg]
      exact Icc_subset_Icc ha hbt
    exact (hac.mono hsub).integral_deriv_eq_sub.symm
  exact discountedOrder hN hφ hσ hj h₂ hg hf hM hb ht htT hi
    hac.intervalIntegrable_deriv hn hinc hU hV x y hxy

theorem weakOrderZero (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g)
    (hf : Continuous f) (hzero : (w-v) 0 = 0)
    (hb : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), Bounds σ g G 0 s)
    (ht : 0 < t) (htT : (t : ℝ) ≤ T) (hi : StrictMonoOn (w-v) (Icc 0 t))
    (hU : HasLimit σ J g f w U) (hV : HasLimit σ J g f v V) (x y : X N)
    (hxy : σ (x-y) < (w-v) t) :
    V (y,t) ≤ U (x,t) := by
  let step (m : ℕ) := (t : ℝ) / (m : ℝ)
  have hpos (m : ℕ) (hm : 0 < m) : 0 < step m :=
    div_pos (NNReal.coe_pos.mpr ht) (Nat.cast_pos.mpr hm)
  have hright : Tendsto step atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_natCast_atTop_atTop.const_div_atTop _, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm using hpos m hm
  refine le_of_tendsto_of_tendsto ((hV.atPoint (y,t)).comp hright)
    ((hU.atPoint (x,t)).comp hright) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hh := hpos m hm
  have he : (m : ℝ) * step m = (t : ℝ) := mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne'
  have hgrid : ((m : ℝ) * step m).toNNReal = t := by rw [he, Real.toNNReal_coe]
  have hgap : σ (x-y) < weightedSignal (w-v) (step m) 0 m / (1 + 0 * step m)^m := by
    rwa [weightedSignalUnit, hgrid, hzero, sub_zero, zero_mul, add_zero, one_pow, div_one]
  rw [weightedSignal_div _ hh le_rfl] at hgap
  have horder := discreteOrder (w := w) (v := v) hN hφ hσ hj h₂ hg hh hf le_rfl hb
    (he.trans_le htT) (by rwa [hgrid]) x y hgap
  rw [hgrid] at horder
  exact horder

end BCF
end
end

/- BcfGeometry.Weight -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}
variable {M r : ℝ} {t : ℝ≥0}

private theorem continuous_mWeight (M t : ℝ) : Continuous (mWeight M t) := by
  unfold mWeight
  fun_prop

theorem cWeight_pos (M : ℝ) (ht : 0 < t) : 0 < cWeight M t := by
  have hp (s : ℝ) : 0 < (mWeight M t s)^2 := pow_pos (Real.exp_pos _) _
  refine Real.sqrt_pos.mpr (intervalIntegral.integral_pos (NNReal.coe_pos.mpr ht)
    ((continuous_mWeight M t).pow 2).continuousOn (fun s _ => (hp s).le) ?_)
  exact ⟨0, ⟨le_rfl, t.coe_nonneg⟩, hp 0⟩

theorem hWeight_continuous (M : ℝ) (t : ℝ≥0) : Continuous (hWeight M t) := by
  have hc := intervalIntegral.continuous_primitive (μ := volume)
    (continuous_mWeight M t).intervalIntegrable 0
  exact (hc.comp (NNReal.continuous_coe.comp (continuous_id.min continuous_const))).div_const _

theorem hWeight_zero (M : ℝ) (t : ℝ≥0) : hWeight M t 0 = 0 := by
  simp [hWeight]

theorem hWeight_data (M : ℝ) (ht : 0 < t) (hr : 0 < r) :
    StrictMonoOn (fun s => r * hWeight M t s) (Icc 0 t) ∧
    ∃ d : ℝ → ℝ, IntervalIntegrable d volume 0 (t : ℝ) ∧
      (∀ s ∈ Ioo 0 (t : ℝ), 0 ≤ d s) ∧
      HasIncrements (fun s => r * hWeight M t s) d t ∧
      (∫ s in (0 : ℝ)..(t : ℝ), mWeight M t s * d s) = r * cWeight M t := by
  have hc := cWeight_pos M ht
  have hm := continuous_mWeight M t
  let d : ℝ → ℝ := fun s => (r / cWeight M t) * mWeight M t s
  have hd : Continuous d := continuous_const.mul hm
  have hp (s : ℝ) : 0 < d s := mul_pos (div_pos hr hc) (Real.exp_pos _)
  have hi : HasIncrements (fun s => r * hWeight M t s) d t := by
    intro u v hu huv hv
    have hu' := Real.toNNReal_le_iff_le_coe.mpr (huv.trans hv)
    have hv' := Real.toNNReal_le_iff_le_coe.mpr hv
    dsimp only [hWeight, d]
    rw [min_eq_left hv', min_eq_left hu', Real.coe_toNNReal _ (hu.trans huv),
      Real.coe_toNNReal _ hu, ← mul_sub, ← sub_div,
      intervalIntegral.integral_interval_sub_left (hm.intervalIntegrable _ _)
        (hm.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    ring
  refine ⟨?_, d, hd.intervalIntegrable _ _, fun s _ => (hp s).le, hi, ?_⟩
  · intro u hu v hv huv
    have huv' := NNReal.coe_lt_coe.mpr huv
    have he := hi u v u.coe_nonneg huv'.le (NNReal.coe_le_coe.mpr hv.2)
    rw [Real.toNNReal_coe, Real.toNNReal_coe] at he
    rw [← sub_pos, he]
    exact intervalIntegral.integral_pos huv' hd.continuousOn (fun s _ => (hp s).le)
      ⟨(u : ℝ), ⟨le_rfl, huv'.le⟩, hp u⟩
  · have hs : (cWeight M t)^2 = ∫ s in (0 : ℝ)..(t : ℝ), (mWeight M t s)^2 :=
      Real.sq_sqrt (Real.sqrt_pos.mp hc).le
    calc
      _ = ∫ s in (0 : ℝ)..(t : ℝ), (r / cWeight M t) * (mWeight M t s)^2 := by
        apply intervalIntegral.integral_congr
        intro s _
        dsimp only [d]
        ring
      _ = r * cWeight M t := by
        rw [intervalIntegral.integral_const_mul, ← hs, sq, ← mul_assoc, div_mul_cancel₀ _ hc.ne']

theorem cWeight_zero (t : ℝ≥0) : cWeight 0 t = Real.sqrt t := by
  simp [cWeight, mWeight, intervalIntegral.integral_const]

theorem cWeight_of_pos (hM : 0 < M) (t : ℝ≥0) :
    cWeight M t = Real.sqrt ((1 - Real.exp (-2*M*t)) / (2*M)) := by
  have h2 : 2 * M ≠ 0 := (mul_pos (by norm_num) hM).ne'
  let F : ℝ → ℝ := fun s => Real.exp (-(2 * M * ((t : ℝ) - s))) / (2 * M)
  have hd (s : ℝ) : HasDerivAt F ((mWeight M t s)^2) s := by
    have he := ((((hasDerivAt_id' s).const_sub (t : ℝ)).const_mul (2 * M)).neg.exp).div_const
      (2 * M)
    rw [mWeight, sq, ← Real.exp_add, show -(M * ((t : ℝ) - s)) + -(M * ((t : ℝ) - s)) =
      -(2 * M * ((t : ℝ) - s)) by ring]
    simpa only [F, Pi.neg_apply, mul_neg_one, neg_neg, mul_div_cancel_right₀ _ h2] using he
  unfold cWeight
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (((continuous_mWeight M t).pow 2).intervalIntegrable _ _)]
  simp only [F, sub_self, mul_zero, neg_zero, Real.exp_zero, sub_zero, ← sub_div,
    neg_mul]

end BCF
end
end

/- BcfGeometry.Optimum -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

theorem optimalWeight (M : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    ∃ H : ℝ → ℝ, (∀ s ∈ Icc 0 (t : ℝ), H s = hWeight M t s.toNNReal) ∧
      AbsolutelyContinuousOnInterval H 0 (t : ℝ) ∧ H 0 = 0 ∧
      (∫ s in (0 : ℝ)..(t : ℝ), deriv H s ^ 2) = 1 ∧
      (∫ s in (0 : ℝ)..(t : ℝ), mWeight M t s * deriv H s) = cWeight M t ∧
      ∀ K : ℝ → ℝ, AbsolutelyContinuousOnInterval K 0 (t : ℝ) → K 0 = 0 →
        (∫ s in (0 : ℝ)..(t : ℝ), deriv K s ^ 2) = 1 →
        (∫ s in (0 : ℝ)..(t : ℝ), mWeight M t s * deriv K s) ≤ cWeight M t := by
  let m := mWeight M t
  let c := cWeight M t
  let H : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, m u / c
  have hc : 0 < c := cWeight_pos M ht
  have hsq : c ^ 2 = ∫ s in (0 : ℝ)..(t : ℝ), m s ^ 2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp hc).le
  have hm : Continuous m := by
    unfold m mWeight
    fun_prop
  have hd : Continuous (fun s => m s / c) := hm.div_const _
  have hder (s : ℝ) : deriv H s = m s / c :=
    intervalIntegral.deriv_integral_right (hd.intervalIntegrable 0 s)
      (hd.stronglyMeasurableAtFilter _ _) hd.continuousAt
  refine ⟨H, ?_, ?_, intervalIntegral.integral_same, ?_, ?_, ?_⟩
  · intro s hs
    dsimp only [H, hWeight]
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2), Real.coe_toNNReal _ hs.1,
      intervalIntegral.integral_div]
  · exact (hd.intervalIntegrable 0 (t : ℝ)).absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc
  · calc
      _ = ∫ s in (0 : ℝ)..(t : ℝ), m s ^ 2 / c ^ 2 := by
        apply intervalIntegral.integral_congr
        intro s _
        change deriv H s ^ 2 = m s ^ 2 / c ^ 2
        rw [hder, div_pow]
      _ = 1 := by rw [intervalIntegral.integral_div, ← hsq, div_self (pow_ne_zero _ hc.ne')]
  · calc
      _ = ∫ s in (0 : ℝ)..(t : ℝ), m s ^ 2 / c := by
        apply intervalIntegral.integral_congr
        intro s _
        change m s * deriv H s = m s ^ 2 / c
        rw [hder, ← mul_div_assoc, sq]
      _ = c := by rw [intervalIntegral.integral_div, ← hsq, sq, mul_self_div_self]
  · intro K hK _ hunit
    have hKsq : IntervalIntegrable (fun s => deriv K s ^ 2) volume 0 (t : ℝ) :=
      intervalIntegral.intervalIntegrable_of_integral_ne_zero (hunit.trans_ne one_ne_zero)
    have hmsq : IntervalIntegrable (fun s => m s ^ 2) volume 0 (t : ℝ) :=
      (hm.pow 2).intervalIntegrable _ _
    have hprod := hK.intervalIntegrable_deriv.continuousOn_mul hm.continuousOn
    change (∫ s in (0 : ℝ)..(t : ℝ), m s * deriv K s) ≤ c
    apply (mul_le_mul_iff_right₀ (mul_pos two_pos hc)).mp
    calc
      _ = ∫ s in (0 : ℝ)..(t : ℝ), (2*c) * (m s * deriv K s) :=
        (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), m s ^ 2 + c ^ 2 * deriv K s ^ 2 := by
        refine intervalIntegral.integral_mono_on t.coe_nonneg (hprod.const_mul _)
          (hmsq.add (hKsq.const_mul _)) fun s _ => ?_
        rw [← mul_pow]
        calc
          _ = 2 * m s * (c * deriv K s) := by ring
          _ ≤ _ := two_mul_le_add_sq _ _
      _ = 2*c*c := by
        rw [intervalIntegral.integral_add hmsq (hKsq.const_mul _),
          intervalIntegral.integral_const_mul, ← hsq, hunit]
        ring

end BCF
end
end

/- BcfGeometry.Gaussian -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
open TauCeti TauCeti.Probability
open scoped InnerProductSpace

abbrev TimeL2 (t : ℝ≥0) := Lp ℝ 2 (timeMeasure t)

def timeUnit (t s : ℝ≥0) : TimeL2 t :=
  indicatorConstLp 2 (measurableSet_Iic (a := s)) (measure_ne_top _ _) (1 : ℝ)

def coordinate (t : ℝ≥0) (f : TimeL2 t) : PathSpace → ℝ :=
  ⇑(isPreBrownianReal_eval_wienerMeasure.wienerIntegral t f)

def residual (t : ℝ≥0) (H : PathSpace) (A : PathSpace → ℝ) (w : PathSpace) : PathSpace :=
  pastPath t w - A w • H

end BCF
end
end

/- BcfGeometry.Integrand -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
open TauCeti TauCeti.Probability
open scoped InnerProductSpace

private theorem integralTimeCoe (g : ℝ → ℝ) (t : ℝ≥0) :
    (∫ s, g s ∂timeMeasure t) = ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  rw [integral_timeMeasure]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le t.coe_nonneg] at hr
  exact congrArg g (Real.coe_toNNReal r hr.1)

theorem weightIntegrand (M : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    ∃ f : TimeL2 t, (⇑f =ᵐ[timeMeasure t] fun s => mWeight M t s / cWeight M t) ∧
      ‖f‖ ^ 2 = 1 ∧ ∀ s : ℝ≥0, ⟪timeUnit t s, f⟫_ℝ = hWeight M t s := by
  let e := fun s : ℝ≥0 => mWeight M t s / cWeight M t
  have hc := cWeight_pos M ht
  have he : Continuous e := by
    unfold e mWeight
    fun_prop
  have hf := he.memLp_timeMeasure 2 t
  refine ⟨hf.toLp e, hf.coeFn_toLp, ?_, ?_⟩
  · have hs : (cWeight M t)^2 = ∫ r in (0 : ℝ)..(t : ℝ), (mWeight M t r)^2 :=
      Real.sq_sqrt (Real.sqrt_pos.mp hc).le
    calc
      _ = ∫ s, ‖e s‖ ^ 2 ∂timeMeasure t := hf.norm_toLp_sq
      _ = ∫ s, (mWeight M t s)^2 / (cWeight M t)^2 ∂timeMeasure t := by
        simp only [e, Real.norm_eq_abs, sq_abs, div_pow]
      _ = ∫ r in (0 : ℝ)..(t : ℝ), (mWeight M t r)^2 / (cWeight M t)^2 :=
        integralTimeCoe (fun r => (mWeight M t r)^2 / (cWeight M t)^2) t
      _ = 1 := by
        rw [intervalIntegral.integral_div, ← hs, div_self (pow_ne_zero 2 hc.ne')]
  · intro s
    have hr : (timeMeasure t).restrict (Iic s) = timeMeasure (min s t) := by
      rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, Ioc_inter_Iic, inf_comm]
    rw [timeUnit, L2.inner_indicatorConstLp_one]
    calc
      _ = ∫ u in Iic s, e u ∂timeMeasure t :=
        integral_congr_ae (ae_restrict_of_ae hf.coeFn_toLp)
      _ = ∫ r in (0 : ℝ)..((min s t : ℝ≥0) : ℝ), mWeight M t r / cWeight M t := by
        rw [hr]
        exact integralTimeCoe (fun r => mWeight M t r / cWeight M t) (min s t)
      _ = hWeight M t s := intervalIntegral.integral_div _ _

end BCF
end
end

/- BcfGeometry.Independence -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
open TauCeti TauCeti.Probability
open scoped InnerProductSpace

-- The L² representatives agree almost surely at each fixed time.
private theorem coordinate_residual_eval (t : ℝ≥0) (H : PathSpace) (f : TimeL2 t)
    (s : ℝ≥0) :
    coordinate t (timeUnit t s - H s • f) =ᵐ[wienerMeasure]
      fun w => residual t H (coordinate t f) w s := by
  have B := isPreBrownianReal_eval_wienerMeasure
  have he : B.wienerIntegral t (timeUnit t s) = B.toL2 (min t s) := by
    rw [timeUnit, B.wienerIntegral_indicatorConstLp_Iic, one_smul, min_comm]
  change ⇑(B.wienerIntegral t (timeUnit t s - H s • f)) =ᵐ[wienerMeasure] _
  rw [map_sub, map_smul, he]
  filter_upwards [Lp.coeFn_sub (B.toL2 (min t s)) (H s • B.wienerIntegral t f),
    Lp.coeFn_smul (H s) (B.wienerIntegral t f), B.coeFn_toL2 (min t s)]
    with w hsub hsmul hw
  change _ = w (min t s) - B.wienerIntegral t f w * H s
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hw, mul_comm]

-- The Borel σ-algebra on continuous paths is generated by the evaluations.
private theorem indep_of_path_coordinates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → PathSpace} {A : Ω → ℝ}
    (hi : IndepFun (fun w s => Z w s) A P) : IndepFun Z A P := by
  let F := fun w s => Z w s
  have hF : Measurable[MeasurableSpace.comap F inferInstance] F :=
    Measurable.of_comap_le le_rfl
  have hZ : Measurable[MeasurableSpace.comap F inferInstance] Z := by
    let : MeasurableSpace Ω := MeasurableSpace.comap F inferInstance
    exact ContinuousMap.measurable_iff_eval.mpr fun s => (measurable_pi_apply s).comp hF
  exact indep_of_indep_of_le_left hi hZ.comap_le

theorem projectionLaw (t : ℝ≥0) (H : PathSpace) (f : TimeL2 t)
    (hu : ‖f‖ ^ 2 = 1) (hi : ∀ s : ℝ≥0, ⟪timeUnit t s, f⟫_ℝ = H s) :
    let A := coordinate t f
    let Z := residual t H A
    Measurable A ∧ Measurable Z ∧ HasLaw A (gaussianReal 0 1) wienerMeasure ∧
    IndepFun Z A wienerMeasure ∧
    HasLaw (fun w => (Z w, A w))
      ((wienerMeasure.map Z).prod (gaussianReal 0 1)) wienerMeasure := by
  intro A Z
  have B := isPreBrownianReal_eval_wienerMeasure
  have hA : Measurable A := (Lp.stronglyMeasurable (B.wienerIntegral t f)).measurable
  have hX (s : ℝ≥0) : Measurable fun w => Z w s :=
    (ContinuousMap.measurable_eval (min t s)).sub (hA.mul_const (H s))
  have hZ : Measurable Z := ContinuousMap.measurable_iff_eval.mpr hX
  have hLaw : HasLaw A (gaussianReal 0 1) wienerMeasure := by
    have hn : ‖f‖₊ ^ 2 = 1 := by
      apply NNReal.coe_injective
      rw [NNReal.coe_pow, coe_nnNorm, NNReal.coe_one, hu]
    have hl := B.hasLaw_wienerIntegral t f
    rw [hn] at hl
    exact hl
  let g := fun s => timeUnit t s - H s • f
  let X := fun s w => Z w s
  let Y := fun _ : Unit => A
  have he (s : ℝ≥0) : coordinate t (g s) =ᵐ[wienerMeasure] X s :=
    coordinate_residual_eval t H f s
  have hg : IsGaussianProcess (Sum.elim X Y) wienerMeasure := by
    refine ((B.isGaussianProcess_wienerIntegral t).comp_right
      (Sum.elim g (fun _ : Unit => f))).congr ?_
    rintro (s | _)
    · exact he s
    · exact EventuallyEq.rfl
  have hcov (s : ℝ≥0) (u : Unit) : cov[X s, Y u; wienerMeasure] = 0 := by
    rw [TauCeti.covariance_congr_ae (he s).symm EventuallyEq.rfl]
    refine (B.covariance_wienerIntegral t (g s) f).trans ?_
    dsimp only [g]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hi, hu,
      mul_one, sub_self]
  have hproc := hg.indepFun_of_covariance_eq_zero (fun s => (hX s).aemeasurable)
    (fun _ => hA.aemeasurable) hcov
  have hind : IndepFun Z A wienerMeasure :=
    indep_of_path_coordinates (hproc.comp measurable_id (measurable_pi_apply ()))
  exact ⟨hA, hZ, hLaw, hind, hind.hasLaw_prod (hasLaw_map hZ.aemeasurable) hLaw⟩

end BCF
end
end

/- BcfGeometry.Bridge -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
open TauCeti TauCeti.Probability
open scoped InnerProductSpace

theorem ordinaryBridge {t : ℝ≥0} (ht : 0 < t) (H : PathSpace)
    (hH : ∀ s, H s = hWeight 0 t s) (f : TimeL2 t)
    (hf : ⇑f =ᵐ[timeMeasure t] fun s => mWeight 0 t s / cWeight 0 t) :
    ∀ᵐ w ∂wienerMeasure, coordinate t f w = w t / Real.sqrt t ∧
      ∀ s ≤ t, residual t H (coordinate t f) w s = w s - (s : ℝ) / t * w t := by
  let c : ℝ := 1 / Real.sqrt t
  have he : f = indicatorConstLp 2 (measurableSet_Iic (a := t)) (measure_ne_top _ _) c := by
    apply Lp.ext
    filter_upwards [hf, ae_mem_Ioc_timeMeasure t,
      indicatorConstLp_coeFn_mem (p := 2) (μ := timeMeasure t)
        (hs := measurableSet_Iic (a := t)) (hμs := measure_ne_top _ _) (c := c)] with s h hs hi
    rw [hi hs.2, h]
    simp [c, mWeight, cWeight_zero]
  have B := isPreBrownianReal_eval_wienerMeasure
  have ha : coordinate t f =ᵐ[wienerMeasure] fun w => w t / Real.sqrt t := by
    change ⇑(B.wienerIntegral t f) =ᵐ[wienerMeasure] _
    rw [he, B.wienerIntegral_indicatorConstLp_Iic, min_self]
    filter_upwards [Lp.coeFn_smul c (B.toL2 t), B.coeFn_toL2 t] with w hsmul hw
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hw]
    exact one_div_mul_eq_div _ _
  filter_upwards [ha] with w hw
  refine ⟨hw, fun s hs => ?_⟩
  have hHs : H s = (s : ℝ) / Real.sqrt t := by
    simp [hH, hWeight, mWeight, cWeight_zero, min_eq_left hs, intervalIntegral.integral_const]
  change w (min t s) - coordinate t f w * H s = _
  rw [min_eq_right hs, hw, hHs, div_mul_div_comm, ← sq, Real.sq_sqrt (NNReal.coe_pos.mpr ht).le,
    div_mul_eq_mul_div, mul_comm (w t)]

end BCF
end
end

/- BcfGeometry.Moments -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
open TauCeti TauCeti.Probability
open scoped InnerProductSpace

theorem coordinateMoments (t : ℝ≥0) (H : PathSpace) (f : TimeL2 t)
    (hu : ‖f‖ ^ 2 = 1) (hi : ∀ s : ℝ≥0, ⟪timeUnit t s, f⟫_ℝ = H s) :
    (∫ w, (coordinate t f w)^2 ∂wienerMeasure) = 1 ∧
      ∀ s ≤ t, (∫ w : PathSpace, w s * coordinate t f w ∂wienerMeasure) = H s := by
  have hinner (g : TimeL2 t) :
      (∫ w, coordinate t g w * coordinate t f w ∂wienerMeasure) = ⟪g, f⟫_ℝ := by
    rw [← (isPreBrownianReal_eval_wienerMeasure.wienerIntegral t).inner_map_map g f,
      L2.inner_def]
    simp only [coordinate, RCLike.inner_apply, conj_trivial, mul_comm]
  constructor
  · simp only [sq]
    rw [hinner, real_inner_self_eq_norm_sq, hu]
  · intro s hs
    have he : coordinate t (timeUnit t s) =ᵐ[wienerMeasure] fun w => w s := by
      rw [coordinate, timeUnit, IsPreBrownianReal.wienerIntegral_indicatorConstLp_Iic,
        one_smul, min_eq_left hs]
      exact isPreBrownianReal_eval_wienerMeasure.coeFn_toL2 s
    refine Eq.trans ?_ ((hinner (timeUnit t s)).trans (hi s))
    apply integral_congr_ae
    filter_upwards [he] with w hw
    rw [hw]

end BCF
end
end

/- BcfGeometry.Family -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

def tiltedPath (β : ℝ) (H z : PathSpace) (a : ℝ) : PathSpace :=
  β • ((z - ContinuousMap.const ℝ≥0 (z 0)) + a • H)

def tiltedValue (β : ℝ) (t : ℝ≥0) (H : PathSpace) (S : FlowMap N)
    (z : PathSpace) (a : ℝ) (x : X N) : ℝ :=
  S (tiltedPath β H z a) (x,t)

def PhaseFamily (σ : Field N) (k : ℝ) (V : PathSpace → ℝ → Field N) : Prop :=
  0 < k ∧ Continuous (fun p : PathSpace × ℝ × X N => V p.1 p.2.1 p.2.2) ∧
  (∀ z, OrderedAt σ k (V z)) ∧ (∀ z, PhaseCuts σ k (V z)) ∧
  Measurable (fun p : PathSpace × X N => qNeg (V p.1) p.2) ∧
  Measurable (fun p : PathSpace × X N => qNonpos (V p.1) p.2)

def CoincidentCuts (V : ℝ → Field N) : Prop :=
  qNeg V = qNonpos V ∧ ∀ a x, V a x = 0 ↔ qNeg V x = (a : EReal)

end BCF
end
end

/- BcfGeometry.Threshold -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}
variable {σ : Field N} {k : ℝ}

private theorem thresholdLt {P : ℝ → Prop} {c : EReal} :
    c < cut P ↔ ∃ a : ℝ, P a ∧ c < (a : EReal) := by
  simp only [cut, lt_iSup_iff, exists_prop]

private theorem thresholdLe {P : ℝ → Prop} {a : ℝ} (ha : P a) : (a : EReal) ≤ cut P := by
  unfold cut
  exact le_iSup₂ (f := fun b (_ : P b) => (b : EReal)) a ha

private theorem thresholdOrdered {V : ℝ → Field N}
    (hσ : NormData σ) (hk : 0 < k) (ho : OrderedAt σ k V)
    (x : X N) {a b : ℝ} (hab : b < a) : V b x ≤ V a x := by
  apply ho a b hab x x
  rw [sub_self, (hσ.2.1 0).mpr rfl]
  exact mul_pos hk (sub_pos.mpr hab)

private theorem thresholdCases (hσ : NormData σ) (hk : 0 < k)
    (P : X N → ℝ → Prop)
    (hp : ∀ a b : ℝ, b < a → ∀ x y, σ (x-y) < k*(a-b) → P x a → P y b) :
    CutCases σ k (fun x => cut (P x)) := by
  let q := fun x => cut (P x)
  have shift (x y : X N) : q x ≤ q y + ((σ (x-y) / k : ℝ) : EReal) := by
    change (⨆ a : ℝ, ⨆ _ : P x a, (a : EReal)) ≤ _
    refine iSup₂_le fun a ha => ?_
    rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      ← EReal.coe_sub]
    by_contra! h
    obtain ⟨b, hb, hba⟩ := EReal.exists_between_coe_real h
    have hlt : b < a - σ (x-y) / k := EReal.coe_lt_coe_iff.mp hba
    have hab := hlt.trans_le (sub_le_self a (div_nonneg (hσ.1 _) hk.le))
    have hxy := (div_lt_iff₀' hk).mp (lt_sub_comm.mp hlt)
    exact hb.not_ge (thresholdLe (P := P y) (hp a b hab x y hxy ha))
  by_cases ht : ∃ x, q x = ⊤
  · obtain ⟨x,hx⟩ := ht
    left
    intro y
    change q y = ⊤
    by_contra hy
    exact ((shift x y).trans_lt (EReal.add_lt_top hy (EReal.coe_ne_top _))).ne hx
  by_cases hb : ∃ y, q y = ⊥
  · obtain ⟨y,hy⟩ := hb
    right
    left
    intro x
    have h := shift x y
    rw [hy, EReal.bot_add] at h
    exact le_bot_iff.mp h
  have hq (x : X N) : q x = ((q x).toReal : EReal) :=
    (EReal.coe_toReal (fun h => ht ⟨x,h⟩) (fun h => hb ⟨x,h⟩)).symm
  have bound (x y : X N) : (q x).toReal - (q y).toReal ≤ σ (x-y) / k := by
    apply sub_le_iff_le_add'.mpr
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_add, ← hq x, ← hq y]
    exact shift x y
  refine Or.inr (Or.inr ⟨fun x => (q x).toReal, hq, fun x y => ?_⟩)
  have he : σ (y-x) = σ (x-y) := by
    simpa only [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] using hσ.2.2.1 (-1) (x-y)
  exact abs_sub_le_iff.mpr ⟨bound x y, (bound y x).trans_eq (congrArg (· / k) he)⟩

private theorem thresholdMeasurable {Z : Type*} [MeasurableSpace Z]
    (P : Z → ℝ → Prop) (hdown : ∀ z a b, b < a → P z a → P z b)
    (hm : ∀ r : ℚ, MeasurableSet {z | P z r}) :
    Measurable (fun z => cut (P z)) := by
  refine measurable_of_Ioi fun c => ?_
  have hset : (fun z => cut (P z)) ⁻¹' Ioi c =
      ⋃ r : ℚ, ⋃ _ : c < ((r : ℝ) : EReal), {z | P z r} := by
    ext z
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro hz
      obtain ⟨a, ha, hca⟩ := thresholdLt.mp hz
      obtain ⟨r, hr, hra⟩ := EReal.lt_iff_exists_rat_btwn.mp hca
      exact ⟨r, hr, hdown z a r (EReal.coe_lt_coe_iff.mp hra) ha⟩
    · rintro ⟨r,hr,hz⟩
      exact hr.trans_le (thresholdLe (P := P z) hz)
  rw [hset]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => hm r

theorem thresholds {V : ℝ → Field N}
    (hσ : NormData σ) (hk : 0 < k) (ho : OrderedAt σ k V)
    (hc : ∀ x, Continuous (fun a => V a x)) :
    PhaseCuts σ k V := by
  refine ⟨thresholdCases hσ hk (fun x a => V a x < 0)
    (fun a b hab x y hxy ha => (ho a b hab x y hxy).trans_lt ha),
    thresholdCases hσ hk (fun x a => V a x ≤ 0)
    (fun a b hab x y hxy ha => (ho a b hab x y hxy).trans ha), ?_, ?_⟩
  · intro x
    unfold qNeg cut
    refine iSup₂_le fun a ha => ?_
    exact thresholdLe (P := fun b => V b x ≤ 0) ha.le
  intro a x
  constructor
  · constructor
    · intro ha
      have he : ∀ᶠ b in 𝓝[>] a, V b x < 0 :=
        (hc x).continuousWithinAt.tendsto.eventually (gt_mem_nhds ha)
      obtain ⟨b,hb,hb'⟩ := (eventually_mem_nhdsWithin.and he).exists
      exact thresholdLt.mpr ⟨b, hb', EReal.coe_lt_coe_iff.mpr hb⟩
    · intro h
      obtain ⟨b,hb,hab⟩ := thresholdLt.mp h
      exact (thresholdOrdered hσ hk ho x (EReal.coe_lt_coe_iff.mp hab)).trans_lt hb
  · constructor
    · exact fun ha => thresholdLe (P := fun b => V b x ≤ 0) ha
    · intro h
      by_contra! hpos
      have he : ∀ᶠ b in 𝓝[<] a, 0 < V b x :=
        (hc x).continuousWithinAt.tendsto.eventually (lt_mem_nhds hpos)
      obtain ⟨b,hb,hb'⟩ := (eventually_mem_nhdsWithin.and he).exists
      have hlt := (EReal.coe_lt_coe_iff.mpr hb).trans_le h
      obtain ⟨c,hc',hbc⟩ := thresholdLt.mp hlt
      exact hb'.not_ge ((thresholdOrdered hσ hk ho x (EReal.coe_lt_coe_iff.mp hbc)).trans hc')

theorem measurableThresholds {V : PathSpace → ℝ → Field N}
    (hσ : NormData σ) (hk : 0 < k) (ho : ∀ z, OrderedAt σ k (V z))
    (hm : ∀ a : ℝ, Measurable (fun p : PathSpace × X N => V p.1 a p.2)) :
    Measurable (fun p : PathSpace × X N => qNeg (V p.1) p.2) ∧
    Measurable (fun p : PathSpace × X N => qNonpos (V p.1) p.2) := by
  constructor
  · exact thresholdMeasurable (fun (p : PathSpace × X N) a => V p.1 a p.2 < 0)
      (fun p _ _ h ha => (thresholdOrdered hσ hk (ho p.1) p.2 h).trans_lt ha)
      (fun r => measurableSet_lt (hm r) measurable_const)
  · exact thresholdMeasurable (fun (p : PathSpace × X N) a => V p.1 a p.2 ≤ 0)
      (fun p _ _ h ha => (thresholdOrdered hσ hk (ho p.1) p.2 h).trans ha)
      (fun r => measurableSet_le (hm r) measurable_const)

end BCF
end
end

/- BcfGeometry.Ordered -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}
variable {β G M T : ℝ} {t : ℝ≥0} {φ ψ f : Field N} {J : Solver N} {g : Force N}

theorem tiltedPath_good {H : PathSpace} (hH : H 0 = 0) (β : ℝ) (z : PathSpace) (a : ℝ) :
    GoodPath (tiltedPath β H z a) := by
  refine ⟨(tiltedPath β H z a).continuous, ?_⟩
  change β * (z 0 - z 0 + a * H 0) = 0
  rw [hH, mul_zero, sub_self, add_zero, mul_zero]

theorem ordered (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce (polar ψ) g)
    (hf : Continuous f) (hM : 0 ≤ M)
    (hb : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), Bounds (polar ψ) g G M s)
    (ht : 0 < t) (htT : (t : ℝ) ≤ T) (hβ : 0 < β)
    {H : PathSpace} (hH : ∀ s, H s = hWeight M t s)
    {S : FlowMap N} (hS : Continuous S)
    (hl : ∀ w : PathSpace, GoodPath w → HasLimit (polar ψ) J g f w (S w)) :
    PhaseFamily (polar ψ) (β * cWeight M t) (tiltedValue β t H S) := by
  have hσ := hψ.polar_norm
  have hk := mul_pos hβ (cWeight_pos M ht)
  have hz : H 0 = 0 := (hH 0).trans (hWeight_zero M t)
  let V := tiltedValue β t H S
  have hc : Continuous (fun p : PathSpace × ℝ × X N => V p.1 p.2.1 p.2.2) := by
    have hc₀ : Continuous (fun z : PathSpace => z - ContinuousMap.const ℝ≥0 (z 0)) :=
      continuous_id.sub (ContinuousMap.continuous_const'.comp (continuous_eval_const 0))
    have hc₁ : Continuous (fun p : PathSpace × ℝ × X N => tiltedPath β H p.1 p.2.1) :=
      (show Continuous (fun _ : PathSpace × ℝ × X N => β) from continuous_const).smul
        ((hc₀.comp continuous_fst).add
          ((continuous_fst.comp continuous_snd).smul
          (show Continuous (fun _ : PathSpace × ℝ × X N => H) from continuous_const)))
    exact (hS.comp hc₁).eval ((continuous_snd.comp continuous_snd).prodMk continuous_const)
  have ho : ∀ z, OrderedAt (polar ψ) (β * cWeight M t) (V z) := by
    intro z a b hba x y hxy
    have he : (⇑(tiltedPath β H z a) - ⇑(tiltedPath β H z b) : Signal) =
        fun s => β * (a-b) * hWeight M t s := by
      funext s
      change β * (z s - z 0 + a * H s) - β * (z s - z 0 + b * H s) = _
      rw [hH]
      ring
    obtain ⟨hi, d, hd, hn, hinc, hh⟩ := hWeight_data M ht (mul_pos hβ (sub_pos.mpr hba))
    exact discountedOrder hN hφ hσ hj h₂ hg hf hM hb ht htT
      (by rw [he]; exact hi) hd hn (by rw [he]; exact hinc)
      (hl _ (tiltedPath_good hz β z a)) (hl _ (tiltedPath_good hz β z b)) x y
      (by rw [hh, mul_right_comm β]; exact hxy)
  refine ⟨hk, hc, ho, fun z => thresholds hσ hk (ho z) (fun x => ?_),
    measurableThresholds hσ hk ho (fun a => ?_)⟩
  · exact hc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  · exact (hc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).measurable

theorem phaseFamily_exists (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hcv : CMNP.converges φ ψ)
    (hg : LocalForce (polar ψ) g) (hf : UniformContinuous f) :
    ∃ S : FlowMap N, Continuous S ∧ StronglyMeasurable S ∧
      (∀ w : PathSpace, GoodPath w → HasLimit (polar ψ) J g f w (S w) ∧
        MeshStability (polar ψ) J g f w (S w)) ∧
      ∀ (β M G T : ℝ) (t : ℝ≥0), 0 < β → 0 ≤ M → 0 < t → (t : ℝ) ≤ T →
        (∀ᵐ s ∂(volume.restrict (Icc 0 T)), Bounds (polar ψ) g G M s) →
        ∃ H : PathSpace, (∀ s, H s = hWeight M t s) ∧
          PhaseFamily (polar ψ) (β * cWeight M t) (tiltedValue β t H S) := by
  obtain ⟨S, hs, hm, hl⟩ := existsContinuousFlow
    (fun w hw => uniformDataLimit hN hφ hψ hj h₂ hcv hg hf hw)
  refine ⟨S, hs, hm, hl, ?_⟩
  intro β M G T t hβ hM ht htT hb
  let H : PathSpace := ⟨hWeight M t, hWeight_continuous M t⟩
  exact ⟨H, fun _ => rfl, ordered hN hφ hψ hj h₂ hg hf.continuous hM hb ht htT hβ
    (fun _ => rfl) hs (fun w hw => (hl w hw).1)⟩

end BCF
end
end

/- BcfGeometry.Equality -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

theorem CutCases.continuous {σ : Field N} {k : ℝ} {q : X N → EReal}
    (hc : CutCases σ k q) (hσ : NormData σ) (hk : 0 < k) : Continuous q := by
  rcases hc with h | h | ⟨r, hr, hbound⟩
  · rw [show q = fun _ => ⊤ from funext h]
    exact continuous_const
  · rw [show q = fun _ => ⊥ from funext h]
    exact continuous_const
  · have hl : Lip r := hσ.lip_of_bound (K := k⁻¹) (inv_nonneg.mpr hk.le) fun x y => by
      simpa only [div_eq_mul_inv, mul_comm] using hbound x y
    rw [show q = fun x => (r x : EReal) from funext hr]
    exact continuous_coe_real_ereal.comp hl.continuous

theorem commonThreshold {σ : Field N} {k : ℝ} {V : PathSpace → ℝ → Field N}
    (hσ : NormData σ) (hk : 0 < k) (hc : ∀ z, PhaseCuts σ k (V z))
    (ν : Measure PathSpace)
    (hn : ∀ x, ∀ᵐ p ∂ν.prod (gaussianReal 0 1), V p.1 p.2 x ≠ 0) :
    ∀ᵐ z ∂ν, CoincidentCuts (V z) := by
  have point (x : X N) : ∀ᵐ z ∂ν, qNeg (V z) x = qNonpos (V z) x := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hn x)] with z hz
    obtain ⟨_, _, hle, hphase⟩ := hc z
    refine (hle x).eq_of_not_lt fun hlt => ?_
    have hpos := TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 one_ne_zero hlt
    apply hpos.ne'
    refine measure_mono_null ?_ (ae_iff.mp hz)
    intro a ha
    change ¬ (V z a x ≠ 0)
    change qNeg (V z) x < (a : EReal) ∧ (a : EReal) < qNonpos (V z) x at ha
    have hl := mt (hphase a x).1.mp ha.1.not_gt
    have hr := (hphase a x).2.mpr ha.2.le
    exact fun h => h (le_antisymm hr (not_lt.mp hl))
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (X N)
  filter_upwards [ae_all_iff.mpr (fun n => point (u n))] with z hz
  obtain ⟨hl, hr, _, hphase⟩ := hc z
  have he := hu.equalizer (hl.continuous hσ hk) (hr.continuous hσ hk) (funext hz)
  refine ⟨he, fun a x => ?_⟩
  obtain ⟨hneg,hpos⟩ := hphase a x
  rw [← he] at hpos
  exact ⟨fun h => le_antisymm (not_lt.mp (mt hneg.mpr (not_lt.mpr h.ge))) (hpos.mp h.le),
    fun h => le_antisymm (hpos.mpr h.ge) (not_lt.mp (mt hneg.mp (not_lt.mpr h.le)))⟩

end BCF
end
end

/- BcfGeometry.Transfer -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}
open TauCeti
variable {β G M T : ℝ} {t : ℝ≥0} {φ ψ : Field N} {E : Set (X N)}
    {J : Solver N} {g : Force N}

private theorem flowProps (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce (polar ψ) g)
    (he : Initial (polar ψ) E)
    {S : FlowMap N} (hS : Continuous S)
    (hl : ∀ w : PathSpace, GoodPath w →
      HasLimit (polar ψ) J g (sd (polar ψ) E) w (S w) ∧
        MeshStability (polar ψ) J g (sd (polar ψ) E) w (S w))
    : FlowProperties φ ψ g E J S := by
  have hσ := hψ.polar_norm
  have hf := (sd_lip hσ he.1).continuous
  obtain ⟨c,_,hc,_,hcomp⟩ := polarComparison hφ hψ
  refine ⟨hS.stronglyMeasurable, fun v _ h hh p => levelFinite hN hφ hσ hj h₂ hg hh hf v p,
    c, hc, fun y => (hcomp y).1, fun w hw => ?_⟩
  obtain ⟨hu,hmesh⟩ := hl w hw
  exact ⟨hu,hmesh,rangePersists hN hφ hσ hj h₂ hg hc (fun y => (hcomp y).1) hf hu⟩

private theorem atTime (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce (polar ψ) g)
    (he : Initial (polar ψ) E) {H : PathSpace} (hz : H 0 = 0)
    {S : FlowMap N}
    (hl : ∀ w : PathSpace, GoodPath w →
      HasLimit (polar ψ) J g (sd (polar ψ) E) w (S w) ∧
        MeshStability (polar ψ) J g (sd (polar ψ) E) w (S w))
    {w z : PathSpace} {a : ℝ} (x : X N) (h0 : w 0 = 0)
    (hpath : ∀ s ≤ t, w s = z s + a * H s) :
    S (β • w) (x,t) = tiltedValue β t H S z a x := by
  have hσ := hψ.polar_norm
  have hf := (sd_lip hσ he.1).continuous
  have hz0 : z 0 = 0 := by
    simpa only [h0, hz, mul_zero, add_zero] using (hpath 0 bot_le).symm
  have hgood : GoodPath (β • w : PathSpace) := by
    refine ⟨(β • w : PathSpace).continuous, ?_⟩
    change β * w 0 = 0
    rw [h0, mul_zero]
  have hgood' := tiltedPath_good hz β z a
  have hu := (hl _ hgood).1
  have hv := (hl _ hgood').1
  refine HasLimit.causal hN hφ hσ hj h₂ hg hf continuous_id monotone_id rfl
    (sd_lipschitz hσ hσ.continuous he.1) hgood hgood' hu hv (x,t) ?_
  intro s hs
  change β * w s = β * (z s - z 0 + a * H s)
  rw [hpath s hs, hz0, sub_zero]

private theorem transferCuts {σ : Field N} {k : ℝ} {V : PathSpace → ℝ → Field N}
    (hσ : NormData σ) (hV : PhaseFamily σ k V) (Z : PathSpace → PathSpace) (A : PathSpace → ℝ)
    (hm : AEMeasurable (fun w => (Z w, A w)) wienerMeasure)
    (hlaw : wienerMeasure.map (fun w => (Z w, A w)) =
      (wienerMeasure.map Z).prod (gaussianReal 0 1))
    (h : ∀ x, ∀ᵐ w ∂wienerMeasure, V (Z w) (A w) x ≠ 0) :
    ∀ᵐ z ∂wienerMeasure.map Z, CoincidentCuts (V z) := by
  obtain ⟨hk, hc, _, hcuts, _⟩ := hV
  refine commonThreshold hσ hk hcuts _ (fun x => ?_)
  have hc' : Continuous (fun p : PathSpace × ℝ => V p.1 p.2 x) :=
    hc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  rw [← hlaw]
  exact (ae_map_iff hm (measurableSet_eq_fun hc'.measurable measurable_const).compl).mpr (h x)

private theorem pointTest (U : PathSpace → C(Y N, ℝ)) (h : NoZeroExtrema U wienerMeasure)
    (ht : 0 < t) (x : X N) : ∀ᵐ w ∂wienerMeasure, U w (x,t) ≠ 0 := by
  have htest := h {(x,t)} isCompact_singleton (singleton_nonempty _) (by
    rintro p rfl
    exact ht)
  filter_upwards [htest] with w hw
  intro heq
  apply hw.1
  rw [image_singleton, heq]
  exact isLeast_singleton

theorem commonThresholdOfLaw (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce (polar ψ) g)
    (he : Initial (polar ψ) E) (hM : 0 ≤ M)
    (hb : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), Bounds (polar ψ) g G M s)
    (ht : 0 < t) (htT : (t : ℝ) ≤ T) (hβ : 0 < β)
    {H : PathSpace} (hH : ∀ s, H s = hWeight M t s)
    {S : FlowMap N} (hS : Continuous S)
    (hl : ∀ w : PathSpace, GoodPath w →
      HasLimit (polar ψ) J g (sd (polar ψ) E) w (S w) ∧
        MeshStability (polar ψ) J g (sd (polar ψ) E) w (S w))
    (Z : PathSpace → PathSpace) (A : PathSpace → ℝ)
    (hm : AEMeasurable (fun w => (Z w, A w)) wienerMeasure)
    (hlaw : wienerMeasure.map (fun w => (Z w, A w)) =
      (wienerMeasure.map Z).prod (gaussianReal 0 1))
    (hrec : ∀ᵐ w ∂wienerMeasure, ∀ s ≤ t, w s = Z w s + A w * H s) :
    ∀ᵐ z ∂wienerMeasure.map Z, CoincidentCuts (tiltedValue β t H S z) := by
  have hσ := hψ.polar_norm
  have hf := (sd_lip hσ he.1).continuous
  have hp := flowProps hN hφ hψ hj h₂ hg he hS hl
  have hn := canonical11 φ ψ g E β hN hφ hψ hg he hβ h₂ J hj S hp
    wienerMeasure isBrownianReal_eval_wienerMeasure
  have hfamily := ordered hN hφ hψ hj h₂ hg hf hM hb ht htT hβ hH hS
    (fun w hw => (hl w hw).1)
  have hz : H 0 = 0 := (hH 0).trans (hWeight_zero M t)
  refine transferCuts hσ hfamily Z A hm hlaw (fun x => ?_)
  filter_upwards [pointTest _ hn ht x, hrec, ae_eval_zero_wienerMeasure] with w hw hpath h0
  have hsame := atTime (β := β) hN hφ hψ hj h₂ hg he hz hl x h0 hpath
  exact hsame.symm.trans_ne hw

end BCF
end
end

/- BcfGeometry.Projection -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}
open TauCeti TauCeti.Probability

def GaussianSplit (M : ℝ) (t : ℝ≥0) (H : PathSpace)
    (A : PathSpace → ℝ) (Z : PathSpace → PathSpace) : Prop :=
  (∀ s, H s = hWeight M t s) ∧
  (∃ f : TimeL2 t, (⇑f =ᵐ[timeMeasure t] fun s => mWeight M t s / cWeight M t) ∧
    ‖f‖ ^ 2 = 1 ∧ A = coordinate t f) ∧
  Z = residual t H A ∧ Measurable A ∧ Measurable Z ∧
  HasLaw A (gaussianReal 0 1) wienerMeasure ∧ IndepFun Z A wienerMeasure ∧
  HasLaw (fun w => (Z w, A w))
    ((wienerMeasure.map Z).prod (gaussianReal 0 1)) wienerMeasure ∧
  (∀ w : PathSpace, ∀ s ≤ t, w s = Z w s + A w * H s) ∧
  (∫ w, (A w)^2 ∂wienerMeasure) = 1 ∧
  (∀ s ≤ t, (∫ w : PathSpace, w s * A w ∂wienerMeasure) = H s) ∧
  (M = 0 → ∀ᵐ w ∂wienerMeasure, A w = w t / Real.sqrt t ∧
    ∀ s ≤ t, Z w s = w s - (s : ℝ) / t * w t)

theorem gaussianProjection (M : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    ∃ (H : PathSpace) (A : PathSpace → ℝ) (Z : PathSpace → PathSpace),
      GaussianSplit M t H A Z := by
  obtain ⟨f, hf, hu, hi⟩ := weightIntegrand M ht
  let H : PathSpace := ⟨hWeight M t, hWeight_continuous M t⟩
  let A := coordinate t f
  obtain ⟨hma, hmz, ha, hind, hlaw⟩ := projectionLaw t H f hu hi
  obtain ⟨hsq, hcross⟩ := coordinateMoments t H f hu hi
  refine ⟨H, A, residual t H A, fun _ => rfl, ⟨f,hf,hu,rfl⟩, rfl, hma, hmz, ha, hind,
    hlaw, ?_, hsq, hcross, ?_⟩
  · intro w s hs
    change w s = w (min t s) - A w * H s + A w * H s
    rw [min_eq_right hs, sub_add_cancel]
  · intro hm
    subst M
    exact ordinaryBridge ht H (fun _ => rfl) f hf

private theorem sliceIdentity {φ ψ f : Field N} {J : Solver N} {g : Force N}
    (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ)
    (hg : LocalForce (polar ψ) g) (hf : UniformContinuous f)
    {S : FlowMap N} (hl : ∀ w : PathSpace, GoodPath w →
      HasLimit (polar ψ) J g f w (S w))
    {H : PathSpace} (hz : H 0 = 0) {t : ℝ≥0} (β : ℝ)
    {A : PathSpace → ℝ} {Z : PathSpace → PathSpace}
    (hr : ∀ w : PathSpace, ∀ s ≤ t, w s = Z w s + A w * H s) :
    ∀ᵐ w ∂wienerMeasure, ∀ x, S (β • w) (x,t) = tiltedValue β t H S (Z w) (A w) x := by
  obtain ⟨m, hm, hmono, hmz, hmod⟩ := hasModulus hψ.polar_norm hf
  filter_upwards [ae_eval_zero_wienerMeasure] with w hw
  have hz0 : Z w 0 = 0 := by
    simpa only [hw, hz, mul_zero, add_zero] using (hr w 0 bot_le).symm
  have hgood : GoodPath (β • w : PathSpace) := by
    refine ⟨(β • w : PathSpace).continuous, ?_⟩
    change β * w 0 = 0
    rw [hw, mul_zero]
  have hgood' := tiltedPath_good hz β (Z w) (A w)
  intro x
  refine HasLimit.causal hN hφ hψ.polar_norm hj h₂ hg hf.continuous hm hmono hmz hmod
    hgood hgood' (hl _ hgood) (hl _ hgood') (x,t) ?_
  intro s hs
  change β * w s = β * (Z w s - Z w 0 + A w * H s)
  rw [hr w s hs, hz0, sub_zero]

theorem phaseThresholds {φ ψ f : Field N} {J : Solver N} {g : Force N}
    (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hcv : CMNP.converges φ ψ)
    (hg : LocalForce (polar ψ) g) (hf : UniformContinuous f) :
    ∃ S : FlowMap N, Continuous S ∧ StronglyMeasurable S ∧
      (∀ w : PathSpace, GoodPath w → HasLimit (polar ψ) J g f w (S w) ∧
        MeshStability (polar ψ) J g f w (S w)) ∧
      ∀ (β M G T : ℝ) (t : ℝ≥0), 0 < β → 0 ≤ M → 0 < t → (t : ℝ) ≤ T →
        (∀ᵐ s ∂(volume.restrict (Icc 0 T)), Bounds (polar ψ) g G M s) →
        ∃ (H : PathSpace) (A : PathSpace → ℝ) (Z : PathSpace → PathSpace),
          GaussianSplit M t H A Z ∧
          PhaseFamily (polar ψ) (β * cWeight M t) (tiltedValue β t H S) ∧
          (∀ᵐ w ∂wienerMeasure, ∀ x, S (β • w) (x,t) = tiltedValue β t H S (Z w) (A w) x) ∧
          ∀ E, Initial (polar ψ) E → f = sd (polar ψ) E →
            ∀ᵐ z ∂wienerMeasure.map Z, CoincidentCuts (tiltedValue β t H S z) := by
  obtain ⟨S, hs, hm, hl, _⟩ := phaseFamily_exists hN hφ hψ hj h₂ hcv hg hf
  refine ⟨S, hs, hm, hl, ?_⟩
  intro β M G T t hβ hM ht htT hb
  obtain ⟨H,A,Z,hsplit⟩ := gaussianProjection M ht
  have hH := hsplit.1
  have hparts := hsplit
  obtain ⟨_,_,_,_,_,_,_,hlaw,hrec,_⟩ := hparts
  have hz := (hH 0).trans (hWeight_zero M t)
  have hu := fun (w : PathSpace) (hw : GoodPath w) => (hl w hw).1
  refine ⟨H,A,Z,hsplit,ordered hN hφ hψ hj h₂ hg hf.continuous hM hb ht htT hβ hH hs hu,
    sliceIdentity hN hφ hψ hj h₂ hg hf hu hz β hrec, ?_⟩
  intro E he heq
  subst f
  exact commonThresholdOfLaw hN hφ hψ hj h₂ hg he hM hb ht htT hβ hH hs hl
    Z A hlaw.aemeasurable hlaw.map_eq (Eventually.of_forall hrec)

end BCF
end
end

/- BcfGeometry.Steep -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

private theorem lowerSlope {M : ℝ} {t : ℝ≥0} (ht : 0 < t)
    {H : PathSpace} (hH : ∀ s, H s = hWeight M t s) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v : ℝ≥0, u ≤ v → v ≤ t →
      c * ((v : ℝ) - u) ≤ H v - H u := by
  have hc : Continuous (mWeight M t) := by unfold mWeight; fun_prop
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr t.coe_nonneg) hc.continuousOn
  have hp := cWeight_pos M ht
  refine ⟨mWeight M t s / cWeight M t, div_pos (Real.exp_pos _) hp, ?_⟩
  intro u v huv hv
  have hi := intervalIntegral.integral_mono_on (μ := volume) (NNReal.coe_le_coe.mpr huv)
    (intervalIntegrable_const (c := mWeight M t s)) (hc.intervalIntegrable _ _)
    (fun r hr => hs (show r ∈ Icc 0 (t : ℝ) from
      ⟨u.coe_nonneg.trans hr.1, hr.2.trans (NNReal.coe_le_coe.mpr hv)⟩))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  rw [hH, hH, hWeight, hWeight, min_eq_left hv, min_eq_left (huv.trans hv), ← sub_div,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), div_mul_eq_mul_div, mul_comm (mWeight M t s)]
  exact div_le_div_of_nonneg_right hi hp.le

private theorem polyUpper (p : Polynomial ℝ) (t : ℝ≥0) :
    ∃ C : ℝ, ∀ u v : ℝ≥0, u ≤ v → v ≤ t →
      polyPath p v - polyPath p u ≤ C * ((v : ℝ) - u) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ))).bddAbove_image
    p.derivative.continuous.continuousOn
  refine ⟨C, fun u v huv hv => ?_⟩
  have hi := intervalIntegral.integral_mono_on (μ := volume) (NNReal.coe_le_coe.mpr huv)
    (p.derivative.continuous.intervalIntegrable _ _) (intervalIntegrable_const (c := C))
    (fun r hr => hC ⟨r,⟨u.coe_nonneg.trans hr.1,hr.2.trans (NNReal.coe_le_coe.mpr hv)⟩,rfl⟩)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => p.hasDerivAt r)
    (p.derivative.continuous.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm _ C] at hi
  change p.eval (v : ℝ) - p.eval 0 - (p.eval (u : ℝ) - p.eval 0) ≤ _
  rwa [sub_sub_sub_cancel_right]

theorem steepApprox {M β δ : ℝ} {t : ℝ≥0} (ht : 0 < t) (hβ : 0 < β) (hδ : 0 < δ)
    {H : PathSpace} (hH : ∀ s, H s = hWeight M t s) (z : PathSpace) (K : ℝ) :
    ∃ (a : ℝ) (v : PathSpace), GoodPath v ∧
      (∀ s ≤ t, |tiltedPath β H z a s - v s| ≤ δ) ∧
      ∀ u v' : ℝ≥0, u ≤ v' → v' ≤ t →
        v v' - v u ≤ -K * ((v' : ℝ) - u) := by
  obtain ⟨c,hc,hs⟩ := lowerSlope ht hH
  have hz : H 0 = 0 := (hH 0).trans (hWeight_zero M t)
  obtain ⟨p,hp⟩ := polynomialSignals (tiltedPath_good hz β z 0)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hp (Icc 0 t) isCompact_Icc) δ hδ).exists
  obtain ⟨C,hC⟩ := polyUpper (p n) t
  let L : ℝ := |C + K| / c
  have hL : 0 ≤ L := div_nonneg (abs_nonneg _) hc.le
  have hK : C + K ≤ L * c := by
    rw [show L * c = |C + K| from div_mul_cancel₀ _ hc.ne']
    exact le_abs_self _
  let v : PathSpace := polyPath (p n) - L • H
  refine ⟨-L / β, v, ⟨v.continuous, ?_⟩, ?_, ?_⟩
  · change polyPath (p n) 0 - L * H 0 = 0
    rw [hz, mul_zero, sub_zero, (polyPath_good _).2]
  · intro s hs
    have hh := hn s ⟨bot_le,hs⟩
    rw [Real.dist_eq] at hh
    change |β * (z s - z 0 + -L / β * H s) - (polyPath (p n) s - L * H s)| ≤ δ
    convert hh.le using 2
    change _ = β * (z s - z 0 + 0 * H s) - polyPath (p n) s
    field_simp
    ring
  · intro u y huy hy
    have hgap := mul_le_mul_of_nonneg_left (hs u y huy hy) hL
    have hb := mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huy))
    change polyPath (p n) y - L * H y - (polyPath (p n) u - L * H u) ≤ _
    linarith only [hgap,hb,hC u y huy hy]

end BCF
end
end

/- BcfGeometry.Outside -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}
variable {φ σ f : Field N} {J : Solver N} {g : Force N}
  {w : Signal} {t : ℝ≥0} {G M T R : ℝ} {U : Y N → ℝ}

private theorem outsideRay (hN : 2 ≤ N) (hσ : NormData σ) (r : ℝ) (x : X N) :
    ∃ y, r < σ y ∧ σ (y-x) = σ y - σ x := by
  obtain ⟨z, hz, hz'⟩ : ∃ z : X N, z ≠ 0 ∧ (x = 0 ∨ z = x) := by
    by_cases hx : x = 0
    · let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      obtain ⟨z, hz⟩ := exists_ne (0 : X N)
      exact ⟨z, hz, Or.inl hx⟩
    · exact ⟨x, hx, Or.inr rfl⟩
  have hp := lt_of_le_of_ne (hσ.1 z) (Ne.symm (mt (hσ.2.1 z).mp hz))
  let e := (σ z)⁻¹ • z
  have he : σ e = 1 := by
    unfold e
    rw [hσ.2.2.1, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hx : σ x • e = x := by
    rcases hz' with hx | rfl
    · rw [hx, (hσ.2.1 0).mpr rfl, zero_smul]
    · exact smul_inv_smul₀ hp.ne' _
  let a := max r (σ x) + 1
  have hr : r < a := (le_max_left _ _).trans_lt (lt_add_one _)
  have ha : σ x < a := (le_max_right _ _).trans_lt (lt_add_one _)
  have hnorm : σ (a • e) = a := by
    rw [hσ.2.2.1, abs_of_pos ((hσ.1 x).trans_lt ha), he, mul_one]
  refine ⟨a • e, hr.trans_eq hnorm.symm, ?_⟩
  have hsub : a • e - x = (a - σ x) • e := by rw [sub_smul, hx]
  rw [hsub, hnorm, hσ.2.2.1, abs_of_nonneg (sub_nonneg.mpr ha.le), he, mul_one]

theorem sdOutside (hN : 2 ≤ N) (hσ : NormData σ) {P : Set (X N)}
    (hp : ProperPhase P) (hP : ∀ x ∈ P, σ x ≤ R) (x : X N) : σ x - R ≤ sd σ P x := by
  obtain ⟨y, hy, hxy⟩ := outsideRay hN hσ R x
  have hyc : y ∈ Pᶜ := fun h => hy.not_ge (hP y h)
  have hd : σ y - R ≤ (ed σ P y).toReal := by
    refine le_ed_toReal hp.1 fun z hz => ?_
    exact (sub_le_sub_left (hP z hz) _).trans (le_of_abs_le (hσ.diff_bound y z))
  have hz := ed_toReal_le_of_mem hσ y hyc
  rw [sub_self, (hσ.2.1 0).mpr rfl] at hz
  have hl := le_of_abs_le (sd_lipschitz hσ hσ.continuous hp y x)
  change (ed σ P y).toReal - (ed σ Pᶜ y).toReal - sd σ P x ≤ σ (y-x) at hl
  rw [hxy] at hl
  linarith only [hd, hz, hl]

theorem outsideOfRadial (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g)
    (hb : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), Bounds σ g G M s)
    (ha : ∀ h r : ℝ, 0 < h → ∀ F : Field N, Lip F → (∀ x, σ x - r ≤ F x) →
      ∀ x, σ x - r ≤ J h F x)
    (hf : Continuous f) (hF : ∀ x, σ x - R ≤ f x) (hw : GoodPath w)
    (hu : HasLimit σ J g f w U) (x : X N) (htT : (t : ℝ) ≤ T) :
    σ x - R + w t - G * (t : ℝ) ≤ U (x,t) := by
  have hphase {h : ℝ} (hh : 0 < h) (l : ℝ) (k : ℕ) (hk : (k : ℝ)*h ≤ T) :
      ∀ z ∈ closedPhase σ J g f w h l k,
        σ z ≤ l + R - w ((k : ℝ)*h).toNNReal + G*((k : ℝ)*h) := by
    induction k with
    | zero =>
      rw [closedPhase_zero, Nat.cast_zero, zero_mul, Real.toNNReal_zero, hw.2,
        sub_zero, mul_zero, add_zero]
      intro z hz
      exact sub_le_iff_le_add.mp ((hF z).trans hz)
    | succ k ih =>
      rw [Nat.cast_succ] at hk ⊢
      have hk' : (k : ℝ)*h ≤ T :=
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh.le).trans hk
      let P := closedPhase σ J g f w h l k
      let r := l + R - w ((k : ℝ)*h).toNNReal + G*((k : ℝ)*h)
      have hP : ∀ z ∈ P, σ z ≤ r := ih hk'
      intro z hz
      rw [closedPhase_succ] at hz
      change z ∈ closedStep σ J g w h k P at hz
      obtain ⟨y, hy, _⟩ := outsideRay hN hσ r 0
      have hp : ProperPhase P := by
        refine ⟨?_, y, fun h => hy.not_ge (hP y h)⟩
        by_contra hn
        have hbad : ¬ ProperPhase P := fun q => hn q.1
        rw [(stationarySteps σ J g w h k hbad).1] at hz
        exact hn ⟨z, hz⟩
      rw [closedStep, ite_eq_left hp] at hz
      change update σ J g w h k P z ≤ 0 at hz
      rw [update_eq] at hz
      have hd (u : X N) : σ u - (r + G*h) ≤ updateData σ g h k P u := by
        have hcell := (updateDataBounds hσ hg.1 hb hh hk hp).2.1 u
        linarith only [sdOutside hN hσ hp hP u, (abs_le.mp hcell).1]
      have hsol := ha h (r + G*h) hh _ (updateData_lip hσ hg hh k hp) hd z
      dsimp only [r] at hsol
      linarith only [hsol, hz]
  rcases (show 0 ≤ t from zero_le).eq_or_lt with ht | ht
  · subst t
    rw [hu.trace, hw.2, NNReal.coe_zero, mul_zero, add_zero, sub_zero]
    exact hF x
  let step (m : ℕ) := (t : ℝ) / (m : ℝ)
  have hpos (m : ℕ) (hm : 0 < m) : 0 < step m :=
    div_pos (NNReal.coe_pos.mpr ht) (Nat.cast_pos.mpr hm)
  have hright : Tendsto step atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_natCast_atTop_atTop.const_div_atTop _, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm using hpos m hm
  refine ge_of_tendsto ((hu.atPoint (x,t)).comp hright) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hh := hpos m hm
  have he : (m : ℝ) * step m = (t : ℝ) := mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne'
  have hfloor : ⌊(t : ℝ) / step m⌋₊ = m := by
    rw [← he, mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
  refine le_csInf (levelFinite hN hφ hσ hj h₂ hg hh hf w (x,t)).1 ?_
  intro l hl
  change x ∈ closedPhase σ J g f w (step m) l ⌊(t : ℝ) / step m⌋₊ at hl
  rw [hfloor] at hl
  have h := hphase hh l m (he.trans_le htT) x hl
  rw [he, Real.toNNReal_coe] at h
  linarith only [h]

end BCF
end
end

/- BcfGeometry.Affine -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}
variable {φ σ f : Field N} {J : Solver N} {g : Force N}
  {w : Signal} {t : ℝ≥0} {G M T R : ℝ} {U : Y N → ℝ}

private theorem supportingVector {a : Field N} (ha : NormData a) (x : X N) :
    ∃ z, polar a z ≤ 1 ∧ ⟪z,x⟫_ℝ = a x := by
  have hc : Continuous (fun z : X N => ⟪z,x⟫_ℝ) := continuous_id.inner continuous_const
  have h₀ : polar a 0 ≤ 1 := ((ha.polar_norm.2.1 0).mpr rfl).trans_le zero_le_one
  obtain ⟨z,hz,hmax⟩ := (ha.polar_norm.compactBall 1).exists_isMaxOn ⟨0,h₀⟩ hc.continuousOn
  have hsup : polar (polar a) x ≤ ⟪z,x⟫_ℝ := by
    change sSup {r | ∃ q, polar a q ≤ 1 ∧ r = ⟪q,x⟫_ℝ} ≤ _
    refine csSup_le ⟨_,z,hz,rfl⟩ ?_
    rintro _ ⟨q,hq,rfl⟩
    exact hmax hq
  rw [ha.bipolar_eq] at hsup
  refine ⟨z,hz,le_antisymm ?_ hsup⟩
  rw [real_inner_comm]
  exact (ha.inner_le x z).trans (mul_le_of_le_one_right (ha.1 x) hz)

theorem affineResolves (hφ : NormData φ) (p : X N) (r h : ℝ) :
    Resolves φ h (fun x => ⟪p,x⟫_ℝ - r) (fun x => ⟪p,x⟫_ℝ - r) := by
  obtain ⟨z,hz,he⟩ := supportingVector hφ p
  have hu : Resolves φ h (fun x => ⟪p,x⟫_ℝ) (fun x => ⟪p,x⟫_ℝ) := by
    refine ⟨⟨_, (InnerProductSpace.toDual ℝ (X N) p).lipschitzWith⟩,
      fun _ => z, aemeasurable_const, ?_, ?_⟩
    · refine Eventually.of_forall fun x => ⟨hz, ?_⟩
      rw [TauCeti.gradient_inner_const_left, he]
    · intro η hη hs
      have hη' : ContDiff ℝ 1 η := hη.of_le (by simp)
      have hd (x : X N) : ⟪z, gradient η x⟫_ℝ = fderiv ℝ η x z := by
        rw [real_inner_comm, inner_gradient_left]
      simp only [sub_self, zero_mul, zero_add, hd]
      rw [integral_const_mul, TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
        hη' hs z, mul_zero]
  simpa only [sub_eq_add_neg] using hu.plus (-r)

theorem radialResolvent (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ)
    (h r : ℝ) (hh : 0 < h) (F : Field N) (hf : Lip F) (hF : ∀ x, σ x - r ≤ F x) :
    ∀ x, σ x - r ≤ J h F x := by
  intro x
  obtain ⟨p,hp,hx⟩ := supportingVector hσ x
  have ha := affineResolves hφ p r h
  have hfix := (hj h hh _ ha.1).unique ha h₂ hh ha.1.localData
  have hb (y : X N) : ⟪p,y⟫_ℝ - r ≤ F y := by
    rw [real_inner_comm]
    have hy := (hσ.inner_le y p).trans (mul_le_of_le_one_right (hσ.1 y) hp)
    exact (sub_le_sub_right hy r).trans (hF y)
  have hc := hj.mono h₂ hh ha.1 hf hb x
  simpa only [hfix, hx] using hc

end BCF
end
end

/- BcfGeometry.Persistent -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}
variable {φ σ f : Field N} {J : Solver N} {g : Force N}
  {w : Signal} {t : ℝ≥0} {G M T R : ℝ} {U : Y N → ℝ}

theorem persistentInterior (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g)
    (hb : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), Bounds σ g G M s)
    (hf : Continuous f) (x : X N) {l : ℝ} (hR : 0 < R)
    (hball : ∀ y, polar φ (y-x) ≤ R → f y ≤ l) (ht : 0 < t) (htT : (t : ℝ) ≤ T)
    (hdec : ∀ u v : ℝ≥0, u ≤ v → v ≤ t →
      w v - w u ≤ - (G + (N : ℝ) / R) * ((v : ℝ) - u))
    (hu : HasLimit σ J g f w U) : U (x,t) ≤ l := by
  have hstay (h : ℝ) (hh : 0 < h) (j : ℕ) (hjt : (j : ℝ) * h ≤ t) :
      ∀ y, polar φ (y-x) ≤ R → y ∈ closedPhase σ J g f w h l j := by
    induction j with
    | zero =>
      rw [closedPhase_zero]
      exact hball
    | succ j ih =>
      rw [Nat.cast_succ] at hjt
      have hleft : (j : ℝ) * h ≤ ((j : ℝ) + 1) * h :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh.le
      have hprev := ih (hleft.trans hjt)
      let P := closedPhase σ J g f w h l j
      rw [closedPhase_succ]
      change ∀ y, polar φ (y-x) ≤ R → y ∈ closedStep σ J g w h j P
      by_cases hp : ProperPhase P
      · have hsize := (updateDataBounds hσ hg.1 hb hh (hjt.trans htT) hp).2.1
        have hdata (y : X N) (hy : polar φ (y-x) ≤ R) : updateData σ g h j P y ≤ G * h := by
          have hd := ed_toReal_le_of_mem hσ y (hprev y hy)
          rw [sub_self, (hσ.2.1 0).mpr rfl] at hd
          have hsd : sd σ P y ≤ 0 := sub_nonpos.mpr (hd.trans ENNReal.toReal_nonneg)
          exact (sub_le_iff_le_add.mp (abs_le.mp (hsize y)).2).trans (add_le_of_nonpos_right hsd)
        have hres := upperOnWulff hN hφ hj h₂ hh x hR (updateData_lip hσ hg hh j hp) hdata
        have hzero : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
        have hw := hdec _ _ (Real.toNNReal_le_toNNReal hleft) (Real.toNNReal_le_iff_le_coe.mpr hjt)
        have hlen : ((j : ℝ) + 1) * h - (j : ℝ) * h = h := by
          rw [add_mul, one_mul, add_sub_cancel_left]
        rw [Real.coe_toNNReal _ (hzero.trans hleft), Real.coe_toNNReal _ hzero, hlen] at hw
        rw [closedStep, ite_eq_left hp]
        intro y hy
        change update σ J g w h j P y ≤ 0
        rw [update_eq]
        exact (add_le_add (hres y hy) hw).trans_eq (by ring)
      · rw [(stationarySteps σ J g w h j hp).1]
        exact hprev
  let step (m : ℕ) := (t : ℝ) / (m : ℝ)
  have hpos (m : ℕ) (hm : 0 < m) : 0 < step m :=
    div_pos (NNReal.coe_pos.mpr ht) (Nat.cast_pos.mpr hm)
  have hright : Tendsto step atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_natCast_atTop_atTop.const_div_atTop _, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm using hpos m hm
  refine le_of_tendsto ((hu.atPoint (x,t)).comp hright) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hh := hpos m hm
  have he : (m : ℝ) * step m = (t : ℝ) := mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne'
  have hfloor : ⌊(t : ℝ) / step m⌋₊ = m := by
    rw [← he, mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
  change gridValue σ J g f w (step m) x ⌊(t : ℝ) / step m⌋₊ ≤ l
  rw [hfloor]
  apply (gridSandwich hN hφ hσ hj h₂ hg hh hf w x m l).2
  apply hstay (step m) hh m he.le x
  rw [sub_self, (hφ.polar_norm.2.1 0).mpr rfl]
  exact hR.le

end BCF
end
end

/- BcfGeometry.Finite -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

def BoundedCuts (σ : Field N) (β G : ℝ) (t : ℝ≥0) (H : PathSpace)
    (E : Set (X N)) (V : PathSpace → ℝ → Field N) : Prop :=
  (∃ R : ℝ, ∀ x ∈ E, σ x ≤ R) ∧ 0 < β * H t ∧
    ∀ z, DecayingCut (qNeg (V z)) ∧ DecayingCut (qNonpos (V z)) ∧
      ∀ R : ℝ, (∀ x ∈ E, σ x ≤ R) → ∀ x,
        qNonpos (V z) x ≤ (((R + G * (t : ℝ) - β * (z t - z 0) - σ x) /
          (β * H t) : ℝ) : EReal)

variable {φ σ ψ : Field N} {J : Solver N} {g : Force N} {E : Set (X N)}
    {t : ℝ≥0} {T M G β : ℝ}

theorem outsideEstimate (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g)
    (hb : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), Bounds σ g G M s)
    (he : ProperPhase E) {R : ℝ} (hE : ∀ x ∈ E, σ x ≤ R) {w : Signal}
    (hw : GoodPath w) {U : Y N → ℝ} (hu : HasLimit σ J g (sd σ E) w U)
    (x : X N) (htT : (t : ℝ) ≤ T) :
    σ x - R + w t - G * (t : ℝ) ≤ U (x,t) := by
  exact outsideOfRadial hN hφ hσ hj h₂ hg hb (radialResolvent hφ hσ hj h₂)
    (sd_lip hσ he).continuous (sdOutside hN hσ he hE) hw hu x htT

private theorem decayFromBound {q : X N → EReal} {k d C : ℝ} (hσ : NormData σ)
    (hc : CutCases σ k q) (hd : 0 < d)
    (hu : ∀ x, q x ≤ (((C - σ x) / d : ℝ) : EReal))
    {x : X N} {a : ℝ} (ha : (a : EReal) < q x) : DecayingCut q := by
  rcases hc with h | h | ⟨r, hr, _⟩
  · have hh := hu x
    rw [h] at hh
    exact False.elim ((EReal.coe_lt_top _).not_ge hh)
  · rw [h] at ha
    exact False.elim (not_lt_of_ge bot_le ha)
  · refine ⟨r, hr, tendsto_atBot.mpr (fun b => ?_)⟩
    filter_upwards [(hσ.compactBall (C - b * d)).compl_mem_cocompact] with y hy
    change ¬σ y ≤ C - b * d at hy
    have hh := hu y
    rw [hr] at hh
    exact (EReal.coe_le_coe_iff.mp hh).trans ((div_le_iff₀ hd).mpr (by linarith))

private theorem interiorBall (hφ : NormData φ) (hσ : NormData σ)
    (he : ProperPhase E) (hne : (interior E).Nonempty) :
    ∃ (x : X N) (d ε : ℝ), 0 < d ∧ 0 < ε ∧
      ∀ y, polar φ (y-x) ≤ d → sd σ E y ≤ -2 * ε := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨c,_,hc,_,hlo⟩ := hσ.equiv
  have hn := (sd_neg_iff hσ hσ.continuous ⟨c,hc,fun y => (hlo y).1⟩ he x).mpr hx
  let ε := -sd σ E x / 4
  have hp : 0 < ε := by dsimp [ε]; linarith
  have hm : sd σ E x < -2 * ε := by dsimp [ε]; linarith
  have hnb := (sd_lip hσ he).continuous.continuousAt (gt_mem_nhds hm)
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnb
  obtain ⟨b,_,hb,_,hbo⟩ := hφ.polar_norm.equiv
  refine ⟨x,b*r,ε,mul_pos hb hr,hp,fun y hy => ?_⟩
  have hmem : y ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (mul_le_mul_iff_right₀ hb).mp ((hbo (y-x)).1.trans hy)
  exact (show sd σ E y < -2 * ε from hsub hmem).le

private theorem properFromBound (hN : 2 ≤ N) (hbd : Bornology.IsBounded E)
    (hne : (interior E).Nonempty) : ProperPhase E := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  refine ⟨hne.mono interior_subset, nonempty_compl.mpr (fun h => ?_)⟩
  rw [h] at hbd
  exact NormedSpace.unbounded_univ ℝ (X N) hbd

private theorem negativeValue (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce (polar ψ) g)
    (hM : 0 ≤ M) (hb : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), Bounds (polar ψ) g G M s)
    (ht : 0 < t) (htT : (t : ℝ) ≤ T) (hβ : 0 < β)
    {H : PathSpace} (hH : ∀ s, H s = hWeight M t s)
    {S : FlowMap N}
    (hl : ∀ w : PathSpace, GoodPath w → HasLimit (polar ψ) J g (sd (polar ψ) E) w (S w))
    (he : ProperPhase E) (hne : (interior E).Nonempty) (z : PathSpace) :
    ∃ (x : X N) (a : ℝ), tiltedValue β t H S z a x < 0 := by
  have hσ := hψ.polar_norm
  obtain ⟨x, d, ε, hd, hε, hball⟩ := interiorBall hφ hσ he hne
  let L := 2 * Real.exp (M * (t : ℝ)) - 1
  have hL : 0 < L := by
    have hexp := Real.one_le_exp_iff.mpr (mul_nonneg hM t.coe_nonneg)
    unfold L
    linarith
  obtain ⟨a,v,hv,hclose,hdec⟩ := steepApprox ht hβ (div_pos hε hL) hH z (G + (N : ℝ)/d)
  have hw := tiltedPath_good ((hH 0).trans (hWeight_zero M t)) β z a
  have hf := (sd_lip hσ he).continuous
  have hneg := persistentInterior hN hφ hσ hj h₂ hg hb hf x hd hball ht htT hdec (hl v hv)
  have hb' : ∀ᵐ s ∂(volume.restrict (Icc 0 (t : ℝ))), Bounds (polar ψ) g G M s :=
    hb.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right htT) le_rfl))
  have hs := HasLimit.signalEstimate hN hφ hσ hj h₂ hg hf continuous_id monotone_id rfl
    (sd_lipschitz hσ hσ.continuous he) hw hv hM hb' (div_pos hε hL).le
    (fun s hst => hclose s (NNReal.coe_le_coe.mp hst)) (hl _ hw) (hl _ hv) (x,t) le_rfl
  change |tiltedValue β t H S z a x - S v (x,t)| ≤ L * (ε / L) at hs
  rw [mul_div_cancel₀ _ hL.ne'] at hs
  exact ⟨x,a,by linarith [(abs_le.mp hs).2]⟩

theorem finiteThresholds (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce (polar ψ) g)
    (hM : 0 ≤ M) (hb : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), Bounds (polar ψ) g G M s)
    (ht : 0 < t) (htT : (t : ℝ) ≤ T) (hβ : 0 < β)
    {H : PathSpace} (hH : ∀ s, H s = hWeight M t s)
    {S : FlowMap N} (hS : Continuous S)
    (hl : ∀ w : PathSpace, GoodPath w → HasLimit (polar ψ) J g (sd (polar ψ) E) w (S w))
    (hbd : Bornology.IsBounded E) (hcl : IsClosed E) (hne : (interior E).Nonempty) :
    BoundedCuts (polar ψ) β G t H E (tiltedValue β t H S) := by
  have hσ := hψ.polar_norm
  have he := properFromBound hN hbd hne
  have hK := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hcl,hbd⟩
  obtain ⟨R,hr⟩ := hK.bddAbove_image hσ.continuous.continuousOn
  have hR : ∀ x ∈ E, polar ψ x ≤ R := fun x hx => hr ⟨x,hx,rfl⟩
  have hz : H 0 = 0 := (hH 0).trans (hWeight_zero M t)
  have hd : 0 < β * H t := by
    have hm := (hWeight_data M ht hβ).1 (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
    simpa only [hH, hWeight_zero, mul_zero] using hm
  obtain ⟨_,_,_,hc,_⟩ := ordered hN hφ hψ hj h₂ hg (sd_lip hσ he).continuous
    hM hb ht htT hβ hH hS hl
  refine ⟨⟨R,hR⟩,hd,fun z => ?_⟩
  let V := tiltedValue β t H S z
  have hbound (r : ℝ) (hr : ∀ x ∈ E, polar ψ x ≤ r) (y : X N) :
      qNonpos V y ≤ (((r + G * (t : ℝ) - β * (z t - z 0) - polar ψ y) /
        (β * H t) : ℝ) : EReal) := by
    refine iSup₂_le (fun a ha => EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hd).mpr ?_))
    have hw := tiltedPath_good hz β z a
    have ho := outsideEstimate hN hφ hσ hj h₂ hg hb he hr hw (hl _ hw) y htT
    change polar ψ y - r + β * (z t - z 0 + a * H t) - G * (t : ℝ) ≤ V a y at ho
    change V a y ≤ 0 at ha
    linarith only [ho, ha]
  obtain ⟨x,a,ha⟩ := negativeValue hN hφ hψ hj h₂ hg hM hb ht htT hβ hH hl he hne z
  obtain ⟨hm,hp,hle,heq⟩ := hc z
  have hlt : (a : EReal) < qNeg V x := (heq a x).1.mp ha
  exact ⟨decayFromBound hσ hm hd (fun y => (hle y).trans (hbound R hR y)) hlt,
    decayFromBound hσ hp hd (hbound R hR) (hlt.trans_le (hle x)), hbound⟩

end BCF
end
end

/- BcfGeometry.Lemma41 -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
open TauCeti
variable {N : ℕ}

theorem lemma41 {φ ψ f : Field N} {J : Solver N} {g : Force N}
    (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hcv : CMNP.converges φ ψ)
    (hg : LocalForce (polar ψ) g) (hf : UniformContinuous f) :
    ∃ S : FlowMap N, Continuous S ∧ StronglyMeasurable S ∧
      (∀ w : PathSpace, GoodPath w → HasLimit (polar ψ) J g f w (S w) ∧
        MeshStability (polar ψ) J g f w (S w)) ∧
      ∀ (β M G T : ℝ) (t : ℝ≥0), 0 < β → 0 ≤ M → 0 < t → (t : ℝ) ≤ T →
        (∀ᵐ s ∂(volume.restrict (Icc 0 T)), Bounds (polar ψ) g G M s) →
        ∃ (H : PathSpace) (A : PathSpace → ℝ) (Z : PathSpace → PathSpace),
          GaussianSplit M t H A Z ∧
          PhaseFamily (polar ψ) (β * cWeight M t) (tiltedValue β t H S) ∧
          (∀ᵐ w ∂wienerMeasure, ∀ x, S (β • w) (x,t) = tiltedValue β t H S (Z w) (A w) x) ∧
          (∀ E, Initial (polar ψ) E → f = sd (polar ψ) E →
            ∀ᵐ z ∂wienerMeasure.map Z, CoincidentCuts (tiltedValue β t H S z)) ∧
          ∀ E, Bornology.IsBounded E → IsClosed E → (interior E).Nonempty →
            f = sd (polar ψ) E → BoundedCuts (polar ψ) β G t H E (tiltedValue β t H S) := by
  obtain ⟨S,hs,hm,hl,hh⟩ := phaseThresholds hN hφ hψ hj h₂ hcv hg hf
  refine ⟨S,hs,hm,hl,?_⟩
  intro β M G T t hβ hM ht htT hb
  obtain ⟨H,A,Z,hgss,hfam,hr,he⟩ := hh β M G T t hβ hM ht htT hb
  refine ⟨H,A,Z,hgss,hfam,hr,he,?_⟩
  intro E hbd hcl hne heq
  subst f
  exact finiteThresholds hN hφ hψ hj h₂ hg hM hb ht htT hβ hgss.1 hs
    (fun w hw => (hl w hw).1) hbd hcl hne

end BCF
end
end

/- BcfGeometry.Pullback -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}
open TauCeti

theorem phaseTransfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {σ : Field N} {β M : ℝ} {t : ℝ≥0} {H : PathSpace} {S : FlowMap N}
    {A : PathSpace → ℝ} {Z : PathSpace → PathSpace}
    (hs : GaussianSplit M t H A Z)
    (hc : PhaseFamily σ (β * cWeight M t) (tiltedValue β t H S))
    (hr : ∀ᵐ w ∂wienerMeasure, ∀ x, S (β • w) (x,t) = tiltedValue β t H S (Z w) (A w) x) :
    ∃ W : Ω → PathSpace, StronglyMeasurable W ∧ (∀ ω, W ω 0 = 0) ∧
      HasLaw W wienerMeasure μ ∧ (∀ᵐ ω ∂μ, ∀ s, W ω s = B s ω) ∧
      HasLaw (fun ω => (Z (W ω), A (W ω))) ((wienerMeasure.map Z).prod (gaussianReal 0 1)) μ ∧
      (∀ᵐ ω ∂μ, Z (W ω) 0 = 0 ∧ (∀ s ≤ t, B s ω = Z (W ω) s + A (W ω) * H s) ∧
        ∀ x, (S (β • W ω) (x,t) < 0 ↔ (A (W ω) : EReal) < qNeg (tiltedValue β t H S (Z (W ω))) x) ∧
          (S (β • W ω) (x,t) ≤ 0 ↔ (A (W ω) : EReal) ≤ qNonpos (tiltedValue β t H S (Z (W ω))) x)) ∧
      ((∀ᵐ z ∂wienerMeasure.map Z, CoincidentCuts (tiltedValue β t H S z)) →
        ∀ᵐ ω ∂μ, ∀ x, S (β • W ω) (x,t) = 0 ↔
          qNeg (tiltedValue β t H S (Z (W ω))) x = (A (W ω) : EReal)) := by
  obtain ⟨W,hm,h0,_,hi,hw⟩ := wienerTransfer hB
  have hW : HasLaw W wienerMeasure μ :=
    ⟨hm.measurable.aemeasurable, eq_wienerMeasure_iff_isBrownianReal.mpr hw⟩
  have pull {p : PathSpace → Prop} (hp : ∀ᵐ w ∂wienerMeasure, p w) :
      ∀ᵐ ω ∂μ, p (W ω) := by
    rw [← hW.map_eq] at hp
    exact ae_of_ae_map hW.aemeasurable hp
  obtain ⟨hH,_,_,_,hz,_,_,hlaw,hrec,_⟩ := hs
  obtain ⟨_,_,_,hcuts,_⟩ := hc
  have hz0 : H 0 = 0 := (hH 0).trans (hWeight_zero M t)
  have he := pull hr
  refine ⟨W,hm,h0,hW,hi,hlaw.comp hW,?_,?_⟩
  · filter_upwards [hi,he] with ω hω hv
    refine ⟨?_,fun s hst => (hω s).symm.trans (hrec (W ω) s hst),fun x => ?_⟩
    · simpa only [h0, hz0, mul_zero, add_zero] using (hrec (W ω) 0 bot_le).symm
    · rw [hv x]
      exact (hcuts (Z (W ω))).2.2.2 (A (W ω)) x
  · intro hco
    have hzco := ae_of_ae_map hz.aemeasurable hco
    filter_upwards [he,pull hzco] with ω hv hcut
    intro x
    rw [hv x]
    exact hcut.2 (A (W ω)) x

end BCF
end
end

/- BcfPerimeter.Terms -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

def levelPhase (closed : Bool) (q : Field N) (a : ℝ) : Set (X N) :=
  if closed then {x | a ≤ q x} else {x | a < q x}

def cutPhase (closed : Bool) (q : X N → EReal) (a : ℝ) : Set (X N) :=
  if closed then {x | (a : EReal) ≤ q x} else {x | (a : EReal) < q x}

def coareaBall (N n : ℕ) : Opens (X N) :=
  ⟨Metric.ball 0 ((n : ℝ) + 1), Metric.isOpen_ball⟩

def exactLevel (E : Set (X N)) (q : Field N) (a : ℝ) : Prop :=
  ∀ n : ℕ, perimeter volume (coareaBall N n) E =
    μHE[N - 1] ((coareaBall N n : Set (X N)) ∩ q ⁻¹' {a}) ∧
    perimeter volume (coareaBall N n) E ≠ ∞

end BCF
end
end

/- BcfPerimeter.Levels -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem measurableLevelPhase (closed : Bool) {q : Field N} (hc : Continuous q) (a : ℝ) :
    MeasurableSet (levelPhase closed q a) := by
  cases closed
  · exact measurableSet_lt measurable_const hc.measurable
  · exact measurableSet_le measurable_const hc.measurable

theorem frontierLevel (closed : Bool) {q : Field N} (hc : Continuous q) (a : ℝ) :
    frontier (levelPhase closed q a) ⊆ q ⁻¹' {a} := by
  intro x hx
  change q x = a
  cases closed
  · exact (frontier_lt_subset_eq (continuous_const (y := a)) hc hx).symm
  · exact (frontier_le_subset_eq (continuous_const (y := a)) hc hx).symm

theorem aeLevelCoincidence {q : Field N} (hm : Measurable q) :
    ∀ᵐ a : ℝ, levelPhase true q a =ᵐ[volume] levelPhase false q a := by
  filter_upwards [(Measure.countable_meas_level_set_pos (μ := volume) hm).ae_notMem volume]
    with a ha
  have hn : volume {x | q x = a} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ha)
  have he : ∀ᵐ x ∂volume, q x ≠ a := by
    simpa only [ae_iff, not_not] using hn
  filter_upwards [he] with x hx
  exact (show a ≤ q x ↔ a < q x from ⟨fun h => h.lt_of_ne hx.symm, le_of_lt⟩)

theorem aeExactLevel {q : Field N} (hq : Lip q) (closed : Bool) :
    ∀ᵐ a : ℝ, exactLevel (levelPhase closed q a) q a := by
  obtain ⟨K,hK⟩ := hq
  have h (n : ℕ) : ∀ᵐ a : ℝ, perimeter volume (coareaBall N n) (levelPhase closed q a) =
      μHE[N - 1] ((coareaBall N n : Set (X N)) ∩ q ⁻¹' {a}) ∧
      perimeter volume (coareaBall N n) (levelPhase closed q a) ≠ ∞ := by
    let D := coareaBall N n
    have hv : volume (D : Set (X N)) ≠ ∞ := measure_ball_lt_top.ne
    have hf := hK.ae_euclideanHausdorffMeasure_inter_preimage_lt_top_of_integrableOn
      D.isOpen.measurableSet.nullMeasurableSet (hK.integrableOn_normDet_adjoint_fderiv hv)
    have he := hK.locallyLipschitz.ae_perimeter_setOf_lt_eq_euclideanHausdorffMeasure D
    simp only [X, finrank_euclideanSpace_fin, Module.finrank_self] at he hf
    filter_upwards [he,hf,aeLevelCoincidence hK.continuous.measurable] with a ha hfin heq
    have hp : perimeter volume D (levelPhase closed q a) = perimeter volume D {x | a < q x} := by
      cases closed
      · rfl
      · exact perimeter_congr_ae (ae_restrict_of_ae heq)
    exact ⟨hp.trans ha, (hp.trans ha).trans_ne hfin.ne⟩
  exact ae_all_iff.mpr h

theorem measurablePhasePerimeter {α : Type*} [MeasurableSpace α] (E : α → Set (X N))
    (hm : MeasurableSet {p : α × X N | p.2 ∈ E p.1}) (U : Opens (X N))
    (hu : volume (U : Set (X N)) ≠ ∞) :
    Measurable (fun p => perimeter volume U (E p)) := by
  let F (p : α) := E p ∩ (U : Set (X N))
  have hf : MeasurableSet {p : α × X N | p.2 ∈ F p.1} :=
    hm.inter (measurable_snd U.isOpen.measurableSet)
  let f (p : α × X N) := (F p.1).indicator (1 : X N → ℝ) p.2
  have hfm : Measurable f := by
    have h : f = {p : α × X N | p.2 ∈ F p.1}.indicator (fun _ => (1 : ℝ)) := by
      ext p
      rfl
    rw [h]
    exact measurable_const.indicator hf
  obtain ⟨C,hC,hsup⟩ := exists_countable_totalVariationOn_eq_iSup (μ := volume) U
  have he (p : α) : perimeter volume U (E p) =
      ⨆ φ ∈ C, ENNReal.ofReal (∫ x, TestFunction.divergenceCLM φ.val x * f (p,x)) := by
    have hFp : MeasurableSet (F p) := (measurable_const.prodMk measurable_id) hf
    have hi : Integrable ((F p).indicator (1 : X N → ℝ)) volume :=
      (integrable_indicator_iff hFp).mpr
        (integrableOn_const (ne_top_of_le_ne_top hu (measure_mono inter_subset_right)))
    have hpe : perimeter volume U (E p) = perimeter volume U (F p) :=
      perimeter_congr_of_inter_eq (by simp [F])
    exact hpe.trans (perimeter_def.trans (hsup _ hi))
  simp_rw [he]
  apply Measurable.biSup _ hC
  intro φ _
  have hw : Measurable (fun p : α × X N => TestFunction.divergenceCLM φ.val p.2) :=
    (TestFunction.divergenceCLM φ.val).continuous.measurable.comp measurable_snd
  exact ENNReal.measurable_ofReal.comp (hw.mul hfm).stronglyMeasurable.integral_prod_right'.measurable

end BCF
end
end

/- BcfPerimeter.Fibers -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem measurableFibers (ν : Measure PathSpace) [IsProbabilityMeasure ν]
    (γ : Measure ℝ) [IsProbabilityMeasure γ]
    {q : PathSpace → Field N} (hc : ∀ z, Continuous (q z))
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2))
    {O : Set (X N)} (ho : IsOpen O) :
    AEMeasurable (fun p : PathSpace × ℝ =>
      μHE[N - 1] (O ∩ (q p.1) ⁻¹' {p.2})) (ν.prod γ) := by
  let u : PathSpace → C(X N, ℝ) := fun z => ⟨q z, hc z⟩
  have hu : Measurable u :=
    ContinuousMap.measurable_iff_eval.mpr fun x =>
      hm.comp (measurable_id.prodMk (measurable_const (a := x)))
  obtain ⟨S, -, hS, hfull⟩ :=
    (MeasurableSet.univ.nullMeasurableSet (μ := ν.map u)).exists_isSigmaCompact_subset_ae_eq
  have hae : ∀ᵐ z ∂ν, u z ∈ S := by
    refine ae_of_ae_map hu.aemeasurable (p := fun v => v ∈ S) ?_
    exact (eventuallyEqSet_iff.mp hfull).mono fun _ hv => hv.mpr (mem_univ _)
  have hprod : ∀ᵐ p ∂ν.prod γ, u p.1 ∈ S := Measure.quasiMeasurePreserving_fst.ae hae
  have hSO : IsSigmaCompact (S ×ˢ O) := by
    let : LocallyCompactSpace O := ho.locallyCompactSpace
    have hO : IsSigmaCompact O := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
    obtain ⟨K, hK, hs⟩ := hS
    obtain ⟨L, hL, ht⟩ := hO
    rw [← hs, ← ht, ← iUnion_prod]
    exact isSigmaCompact_iUnion_of_isCompact _ fun i => (hK i.1).prod (hL i.2)
  let : MetricSpace C(X N, ℝ) := UniformSpace.metricSpace C(X N, ℝ)
  let F : C(X N, ℝ) × X N → C(X N, ℝ) × ℝ := fun p => (p.1, p.1 p.2)
  have hF : Continuous F := continuous_fst.prodMk continuous_eval
  have hmass : Measurable (fun y => μHE[N - 1] ((S ×ˢ O) ∩ F ⁻¹' {y})) := by
    simp_rw [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact (hSO.measurable_hausdorffMeasure_inter_preimage hF.continuousOn _).const_mul _
  refine (hmass.comp ((hu.comp measurable_fst).prodMk measurable_snd)).aemeasurable.congr ?_
  filter_upwards [hprod] with p hp
  have hlevel : (S ×ˢ O) ∩ F ⁻¹' {(u p.1, p.2)} =
      Prod.mk (u p.1) '' (O ∩ (q p.1) ⁻¹' {p.2}) := by
    ext ⟨v, x⟩
    constructor
    · rintro ⟨⟨-, hx⟩, he⟩
      change (v, v x) = (u p.1, p.2) at he
      obtain ⟨rfl, hval⟩ := Prod.mk.inj he
      exact ⟨x, ⟨hx, hval⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hval⟩, he⟩
      rw [← he]
      exact ⟨⟨hp, hy⟩, congrArg (Prod.mk (u p.1)) (show q p.1 y = p.2 from hval)⟩
  have hi : Isometry (Prod.mk (u p.1) : X N → C(X N, ℝ) × X N) := by
    intro x y
    simp [Prod.edist_eq]
  exact (congrArg (μHE[N - 1]) hlevel).trans (hi.euclideanHausdorffMeasure_image _)

end BCF
end
end

/- BcfPerimeter.DeGiorgi -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem perimeterFoundations {E : Set (X N)} (hN : 2 ≤ N)
    (hE : localPerimeter E) (U : Opens (X N)) :
    μHE[N - 1] ((U : Set (X N)) ∩ red E) = perimeter volume U E := by
  have hd : Module.finrank ℝ (X N) = N := finrank_euclideanSpace_fin
  have h := restrict_reducedBoundary_apply (Ω := ⊤) (s := E)
    (hN.trans_eq hd.symm) U.isOpen.measurableSet
  rw [Measure.restrict_apply U.isOpen.measurableSet, hd] at h
  rw [perimeter_def]
  exact h.trans (variationMeasure_preimage_coe (Ω := ⊤) (U := U)
    hE.1 (fun K hK _ => by simpa only [perimeter_def] using hE.2 K hK) le_top)

theorem boundaryFromExact {E : Set (X N)} {q : Field N} {a : ℝ} (hN : 2 ≤ N)
    (hm : MeasurableSet E) (hf : frontier E ⊆ q ⁻¹' {a})
    (he : exactLevel E q a) :
    regularBoundary E ∧ μHE[N - 1] ((q ⁻¹' {a}) \ red E) = 0 := by
  have hcover : (⋃ n : ℕ, (coareaBall N n : Set (X N))) = univ :=
    Metric.iUnion_ball_nat_succ (0 : X N)
  have hloc : localPerimeter E := by
    refine ⟨locallyIntegrableOn_indicator_const hm.nullMeasurableSet (1 : ℝ), ?_⟩
    intro K hK
    have hmono : Monotone (fun n => (coareaBall N n : Set (X N))) := by
      intro i j hij
      exact Metric.ball_subset_ball (add_le_add_left (Nat.cast_le.mpr hij) 1)
    obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => (coareaBall N n : Set (X N)))
      (fun n => (coareaBall N n).isOpen) (hcover ▸ subset_univ K) hmono.directed_le
    exact ⟨coareaBall N n, hn, (he n).2⟩
  have hr : red E ⊆ frontier E := reducedBoundary_subset_frontier
  have hrm : MeasurableSet (red E) := measurableSet_reducedBoundary
  have hnull : μHE[N - 1] ((q ⁻¹' {a}) \ red E) = 0 := by
    rw [← univ_inter ((q ⁻¹' {a}) \ red E), ← hcover, iUnion_inter]
    apply measure_iUnion_null
    intro n
    have hp := perimeterFoundations hN hloc (coareaBall N n)
    have hfin := hp.trans_ne (he n).2
    rw [inter_sdiff_distrib_left, measure_sdiff
      (inter_subset_inter_right _ (hr.trans hf))
      ((coareaBall N n).isOpen.measurableSet.inter hrm).nullMeasurableSet hfin,
      hp, ← (he n).1, tsub_self]
  have hfront : μHE[N - 1] (frontier E \ red E) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff_left hf) hnull
  refine ⟨⟨hloc, hr, ?_, ?_⟩, hnull⟩
  · have hrect := countablyRectifiable_reducedBoundary (μ := volume) (Ω := ⊤) (s := E)
    have hd : Module.finrank ℝ (X N) = N := finrank_euclideanSpace_fin
    rw [hd] at hrect
    exact hrect.mono_ae (ae_subset.mpr hfront)
  · rw [measure_symmDiff_eq_zero_iff, ae_eq_set, sdiff_eq_empty.mpr hr, measure_empty]
    exact ⟨hfront, rfl⟩

end BCF
end
end

/- BcfPerimeter.Joint -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem phaseBoundary (hN : 2 ≤ N) {q : Field N} (hq : Lip q) (closed : Bool) :
    ∀ᵐ a : ℝ, regularBoundary (levelPhase closed q a) ∧
      μHE[N - 1] ((q ⁻¹' {a}) \ red (levelPhase closed q a)) = 0 := by
  filter_upwards [aeExactLevel hq closed] with a he
  exact boundaryFromExact hN (measurableLevelPhase closed hq.continuous a)
    (frontierLevel closed hq.continuous a) he

theorem jointExact (ν : Measure PathSpace) [IsProbabilityMeasure ν] (closed : Bool)
    {q : PathSpace → Field N} (hl : ∀ z, Lip (q z))
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2)) :
    ∀ᵐ p ∂ν.prod (gaussianReal 0 1),
      exactLevel (levelPhase closed (q p.1) p.2) (q p.1) p.2 := by
  let γ := gaussianReal 0 1
  let E (p : PathSpace × ℝ) := levelPhase closed (q p.1) p.2
  have hes : MeasurableSet {p : (PathSpace × ℝ) × X N | p.2 ∈ E p.1} := by
    have hu : Measurable (fun p : (PathSpace × ℝ) × X N => q p.1.1 p.2) :=
      hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    unfold E levelPhase
    cases closed
    · exact measurableSet_lt (measurable_snd.comp measurable_fst) hu
    · exact measurableSet_le (measurable_snd.comp measurable_fst) hu
  let S := {p : PathSpace × ℝ | exactLevel (E p) (q p.1) p.2}
  have hs : NullMeasurableSet S (ν.prod γ) := by
    have eq : S = ⋂ n : ℕ, {p : PathSpace × ℝ |
        perimeter volume (coareaBall N n) (E p) =
          μHE[N - 1] ((coareaBall N n : Set (X N)) ∩ (q p.1) ⁻¹' {p.2}) ∧
        perimeter volume (coareaBall N n) (E p) ≠ ∞} := by
      ext p
      simp [S, exactLevel]
    rw [eq]
    apply NullMeasurableSet.iInter
    intro n
    have hp := measurablePhasePerimeter E hes (coareaBall N n) measure_ball_lt_top.ne
    have hf := measurableFibers ν γ (fun z => (hl z).continuous) hm (coareaBall N n).isOpen
    exact (nullMeasurableSet_eq_fun hp.aemeasurable hf).inter
      (nullMeasurableSet_eq_fun hp.aemeasurable (aemeasurable_const (b := ∞))).compl
  rw [ae_iff]
  change (ν.prod γ) Sᶜ = 0
  rw [Measure.prod_apply₀ hs.compl]
  have hz : (fun z => γ (Prod.mk z ⁻¹' Sᶜ)) = fun _ => 0 := by
    funext z
    exact ae_iff.mp ((gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
      (aeExactLevel (hl z) closed))
  rw [hz, lintegral_zero]

theorem jointBoundary (hN : 2 ≤ N) (ν : Measure PathSpace) [IsProbabilityMeasure ν]
    (closed : Bool) {q : PathSpace → Field N} (hl : ∀ z, Lip (q z))
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2)) :
    ∀ᵐ p ∂ν.prod (gaussianReal 0 1),
      regularBoundary (levelPhase closed (q p.1) p.2) ∧
      μHE[N - 1] (((q p.1) ⁻¹' {p.2}) \ red (levelPhase closed (q p.1) p.2)) = 0 := by
  filter_upwards [jointExact ν closed hl hm] with p he
  have hq := (hl p.1).continuous
  exact boundaryFromExact hN (measurableLevelPhase closed hq p.2) (frontierLevel closed hq p.2) he

end BCF
end
end

/- BcfPerimeter.Weights -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

def normWeight (ψ q : Field N) (x : X N) : ℝ≥0∞ :=
  ENNReal.ofReal (ψ (‖gradient q x‖⁻¹ • gradient q x))

def levelIntegral (ψ q : Field N) (O : Set (X N)) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in O ∩ q ⁻¹' {a}, normWeight ψ q x ∂μHE[N - 1]

end BCF
end
end

/- BcfPerimeter.Gradients -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem measurableGradient {q : PathSpace → Field N} (hl : ∀ z, Lip (q z))
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2)) :
    Measurable (fun p : PathSpace × X N => gradient (q p.1) p.2) := by
  let u : PathSpace → C(X N, ℝ) := fun z => ⟨q z, (hl z).continuous⟩
  have hu : Measurable u :=
    ContinuousMap.measurable_iff_eval.mpr fun x =>
      hm.comp (measurable_id.prodMk (measurable_const (a := x)))
  have hd := measurable_fderiv_with_param ℝ (f := fun v : C(X N, ℝ) => ⇑v)
    continuous_eval
  exact (InnerProductSpace.toDual ℝ (X N)).symm.continuous.measurable.comp
    (hd.comp ((hu.comp measurable_fst).prodMk measurable_snd))

theorem measurableNormWeight {ψ : Field N} (hψ : NormData ψ) {q : PathSpace → Field N} (hl : ∀ z, Lip (q z))
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2)) :
    Measurable (fun p : PathSpace × X N => normWeight ψ (q p.1) p.2) := by
  have hg := measurableGradient hl hm
  exact ENNReal.measurable_ofReal.comp
    (hψ.continuous.measurable.comp (hg.norm.inv.smul hg))

end BCF
end
end

/- BcfPerimeter.Normal -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

private theorem bisector_pos (u v : X N) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : u + v ≠ 0) : 0 < ⟪u + v, u⟫_ℝ ∧ 0 < ⟪u + v, v⟫_ℝ := by
  have he : ⟪u + v, u⟫_ℝ = ⟪u + v, v⟫_ℝ := by
    rw [inner_add_left, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hu, hv, real_inner_comm u v, add_comm]
  have hp := real_inner_self_pos.mpr hne
  rw [inner_add_right] at hp
  constructor <;> linarith only [he, hp]

private theorem no_outward_increase {q : Field N} {x : X N} {a : ℝ} {closed : Bool}
    (hN : 2 ≤ N) (hx : x ∈ red (levelPhase closed q a))
    (ha : q x = a) (hd : DifferentiableAt ℝ q x) (v : X N)
    (hν : 0 < ⟪v, outerNormal volume ⊤ (levelPhase closed q a) x⟫_ℝ)
    (hv : 0 < fderiv ℝ q x v) : False := by
  let D := fderiv ℝ q x
  let ν := outerNormal volume ⊤ (levelPhase closed q a) x
  let R := ‖v‖ + 1
  have hvR : ‖v‖ < R := lt_add_one _
  have hR : 0 < R := (norm_nonneg v).trans_lt hvR
  let ε := D v / R
  have hε : 0 < ε := div_pos hv hR
  have hεv : ε * ‖v‖ < D v :=
    (mul_lt_mul_of_pos_left hvR hε).trans_eq (div_mul_cancel₀ _ hR.ne')
  have hc : Continuous (fun y : X N => ⟪y, ν⟫_ℝ) := continuous_id.inner continuous_const
  have he : Continuous (fun y : X N => ε * ‖y‖) := continuous_const.mul continuous_norm
  have hgood : ∀ᶠ y in 𝓝 v, 0 < ⟪y, ν⟫_ℝ ∧ ‖y‖ < R ∧ ε * ‖y‖ < D y :=
    ((hc.tendsto v).eventually (lt_mem_nhds hν)).and
      (((continuous_norm.tendsto v).eventually (gt_mem_nhds hvR)).and
        (he.continuousAt.eventually_lt D.continuous.continuousAt hεv))
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hgood
  obtain ⟨δ, hδ, hrem⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hd.hasFDerivAt).def hε)
  have hn : 2 ≤ Module.finrank ℝ (X N) := by rwa [finrank_euclideanSpace_fin]
  have hlim := tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter hn
    hx (isCompact_closedBall v ρ)
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (δ / R) := Ioo_mem_nhdsGT (div_pos hδ hR)
  obtain ⟨r, ⟨hr, hrδ⟩, hμ⟩ := (hsmall.and
    (hlim.eventually (gt_mem_nhds (Metric.measure_closedBall_pos volume v hρ)))).exists
  refine hμ.not_ge (measure_mono ?_)
  intro y hy
  obtain ⟨hyν, hyR, hyD⟩ := hball hy
  have hrnorm : ‖r • y‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left hyR hr).trans ((lt_div_iff₀ hR).mp hrδ)
  have h := hrem (r • y) (mem_ball_zero_iff.mpr hrnorm)
  rw [Real.norm_eq_abs, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le,
    mul_left_comm ε r] at h
  have hq : a < q (x + r • y) := by
    change ε * ‖y‖ < fderiv ℝ q x y at hyD
    linarith only [ha, (abs_le.mp h).1, mul_lt_mul_of_pos_left hyD hr]
  refine ⟨mem_symmDiff.mpr (Or.inl ⟨?_, hyν.not_gt⟩), hy⟩
  change x + r • y ∈ levelPhase closed q a
  cases closed
  · exact hq
  · exact hq.le

theorem levelNormal {q : Field N} {x : X N} {a : ℝ} {closed : Bool}
    (hN : 2 ≤ N) (hx : x ∈ red (levelPhase closed q a))
    (ha : q x = a) (hd : DifferentiableAt ℝ q x) (hg : gradient q x ≠ 0) :
    outerNormal volume ⊤ (levelPhase closed q a) x =
      -(‖gradient q x‖⁻¹ • gradient q x) := by
  let ν := outerNormal volume ⊤ (levelPhase closed q a) x
  let u := ‖gradient q x‖⁻¹ • gradient q x
  have hν : ‖ν‖ = 1 := norm_outerNormal hx
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hg
  change ν = -u
  rw [eq_neg_iff_add_eq_zero]
  by_contra hne
  obtain ⟨h₁, h₂⟩ := bisector_pos ν u hν hu hne
  apply no_outward_increase hN hx ha hd (ν + u) h₁
  rw [real_inner_comm u (ν + u)] at h₂
  change 0 < ⟪‖gradient q x‖⁻¹ • gradient q x, ν + u⟫_ℝ at h₂
  rw [real_inner_smul_left, inner_gradient_left] at h₂
  exact pos_of_mul_pos_right h₂ (inv_pos.mpr (norm_pos_iff.mpr hg)).le

end BCF
end
end

/- BcfPerimeter.Identify -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem aeLevelCritical {q : Field N} (hl : Lip q) :
    ∀ᵐ a : ℝ, μHE[N - 1] ((q ⁻¹' {a}) ∩ {x | gradient q x = 0}) = 0 := by
  obtain ⟨_, hq⟩ := hl
  have h := hq.locallyLipschitz.ae_restrict_inter_setOf_regular_preimage_eq univ
  simp only [univ_inter, X, finrank_euclideanSpace_fin, Module.finrank_self] at h
  have hm : MeasurableSet {x | gradient q x = 0} :=
    measurableSet_eq_fun (TauCeti.measurable_gradient q) measurable_const
  filter_upwards [h] with a ha
  rw [inter_comm, ← Measure.restrict_apply hm, ha, Measure.restrict_apply hm]
  refine measure_mono_null (fun x hx => ?_) measure_empty
  obtain ⟨v, hv⟩ := hx.2.1.2 (1 : ℝ)
  have hz : gradient q x = 0 := hx.1
  rw [← inner_gradient_left, hz, inner_zero_left] at hv
  exact (zero_ne_one hv).elim

theorem levelIntegralEq (hN : 2 ≤ N) {q ψ : Field N} (hψ : NormData ψ)
    (hl : Lip q) {a : ℝ} (closed : Bool)
    (hreg : regularBoundary (levelPhase closed q a))
    (hred : μHE[N - 1] ((q ⁻¹' {a}) \ red (levelPhase closed q a)) = 0)
    (hcrit : μHE[N - 1] ((q ⁻¹' {a}) ∩ {x | gradient q x = 0}) = 0)
    {O : Set (X N)} (hO : MeasurableSet O) :
    anisoPerimeter ψ (levelPhase closed q a) O = levelIntegral ψ q O a := by
  have hsub : red (levelPhase closed q a) ⊆ q ⁻¹' {a} := by
    refine hreg.2.1.trans ?_
    intro x hx
    change q x = a
    cases closed
    · exact (frontier_lt_subset_eq (continuous_const (y := a)) hl.continuous hx).symm
    · exact (frontier_le_subset_eq (continuous_const (y := a)) hl.continuous hx).symm
  have he : red (levelPhase closed q a) =ᵐ[μHE[N - 1]] q ⁻¹' {a} := by
    refine ae_eq_set.mpr ⟨?_, hred⟩
    exact measure_mono_null (fun _ hx => (hx.2 (hsub hx.1)).elim) measure_empty
  have hmeas : MeasurableSet (O ∩ q ⁻¹' {a}) :=
    hO.inter (hl.continuous.measurable (measurableSet_singleton a))
  have heO : O ∩ red (levelPhase closed q a) =ᵐ[μHE[N - 1]] O ∩ q ⁻¹' {a} :=
    ae_eq_set_inter .rfl he
  unfold anisoPerimeter levelIntegral
  rw [Measure.restrict_congr_set heO]
  apply lintegral_congr_ae
  refine (ae_restrict_iff' hmeas).mpr ?_
  filter_upwards [compl_mem_ae_iff.mpr hred, compl_mem_ae_iff.mpr hcrit] with x hr hc hx
  have hxr : x ∈ red (levelPhase closed q a) := by
    by_contra hn
    exact hr ⟨hx.2, hn⟩
  have hg : gradient q x ≠ 0 := fun hz => hc ⟨hx.2, hz⟩
  have hd : DifferentiableAt ℝ q x := by
    by_contra hn
    exact hg (gradient_eq_zero_of_not_differentiableAt hn)
  have heven (u : X N) : ψ (-u) = ψ u := by
    simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using hψ.2.2.1 (-1) u
  rw [levelNormal hN hxr hx.2 hd hg, heven]
  rfl

end BCF
end
end

/- BcfPerimeter.WeightedFibers -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem measurableFiberIntegral (ν : Measure PathSpace) [IsProbabilityMeasure ν]
    (γ : Measure ℝ) [IsProbabilityMeasure γ]
    {q : PathSpace → Field N} (hc : ∀ z, Continuous (q z))
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2))
    (hf : ∀ᵐ p ∂ν.prod γ, ∀ n : ℕ,
      μHE[N - 1] ((coareaBall N n : Set (X N)) ∩ (q p.1) ⁻¹' {p.2}) ≠ ∞)
    {w : PathSpace × X N → ℝ≥0∞} (hw : Measurable w) :
    AEMeasurable (fun p : PathSpace × ℝ =>
      ∫⁻ x in (q p.1) ⁻¹' {p.2}, w (p.1,x) ∂μHE[N - 1]) (ν.prod γ) := by
  let B (n : ℕ) := (coareaBall N n : Set (X N))
  have hlocal (n : ℕ) : AEMeasurable (fun p : PathSpace × ℝ =>
      ∫⁻ x in B n ∩ (q p.1) ⁻¹' {p.2}, w (p.1,x) ∂μHE[N - 1]) (ν.prod γ) := by
    -- Include z in the measure so that one fixed weight w works for all slices.
    let κ (p : PathSpace × ℝ) : Measure (PathSpace × X N) :=
      (μHE[N - 1].restrict (B n ∩ (q p.1) ⁻¹' {p.2})).map (Prod.mk p.1)
    have htotal (p : PathSpace × ℝ) :
        κ p univ = μHE[N - 1] (B n ∩ (q p.1) ⁻¹' {p.2}) := by
      dsimp only [κ]
      rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ]
    have hmass : AEMeasurable (fun p => κ p univ) (ν.prod γ) := by
      simp_rw [htotal]
      exact measurableFibers ν γ hc hm (coareaBall N n).isOpen
    have hfinite : ∀ᵐ p ∂ν.prod γ, κ p univ ≠ ∞ := by
      simp_rw [htotal]
      exact hf.mono fun _ hp => hp n
    have hev (s : Set (PathSpace × X N)) (hs : MeasurableSet s) :
        AEMeasurable (fun p => κ p s) (ν.prod γ) := by
      -- Rectangles with an open second factor already generate the product.
      have hopen : IsCountablySpanning {u : Set (X N) | IsOpen u} :=
        ⟨fun _ => univ, fun _ => isOpen_univ (X := X N), iUnion_const _⟩
      have hgen := generateFrom_eq_prod
        (MeasurableSpace.generateFrom_measurableSet (α := PathSpace)) BorelSpace.measurable_eq.symm
        isCountablySpanning_measurableSet hopen
      induction s, hs using MeasurableSpace.induction_on_inter hgen.symm
          (MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_isOpen) with
      | empty => simp only [measure_empty, aemeasurable_const]
      | basic s hs =>
        obtain ⟨A, hA, O, hO, rfl⟩ := hs
        change MeasurableSet A at hA
        change IsOpen O at hO
        have hμ := measurableFibers ν γ hc hm (hO.inter (coareaBall N n).isOpen)
        refine (hμ.indicator (hA.preimage measurable_fst)).congr (Eventually.of_forall fun p => ?_)
        dsimp only [κ]
        rw [Measure.map_apply measurable_prodMk_left (hA.prod hO.measurableSet)]
        by_cases hp : p.1 ∈ A
        · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' A from hp), mk_preimage_prod_right hp,
            Measure.restrict_apply hO.measurableSet, inter_assoc]
        · rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' A from hp), mk_preimage_prod_right_eq_empty hp,
            measure_empty]
      | compl s hs ih =>
        refine (hmass.sub ih).congr ?_
        filter_upwards [hfinite] with p hp
        exact (measure_compl hs (measure_ne_top_of_subset (subset_univ s) hp)).symm
      | iUnion f hd hmeas ih =>
        simp_rw [measure_iUnion hd hmeas]
        exact AEMeasurable.tsum ih
    simpa only [κ, lintegral_map hw measurable_prodMk_left] using
      hw.aemeasurable_lintegral_of_aemeasurable_measure hev
  refine (AEMeasurable.iSup hlocal).congr (Eventually.of_forall fun p => ?_)
  have hmono : Monotone (fun n => B n ∩ (q p.1) ⁻¹' {p.2}) :=
    fun _ _ hij => inter_subset_inter
      (Metric.ball_subset_ball (add_le_add_left (Nat.cast_le.mpr hij) 1)) le_rfl
  have hcover : ⋃ n, B n = univ := Metric.iUnion_ball_nat_succ 0
  have hi := setLIntegral_iUnion_of_directed (μ := μHE[N - 1]) (fun x => w (p.1,x)) hmono.directed_le
  rw [← iUnion_inter, hcover, univ_inter] at hi
  exact hi.symm

end BCF
end
end

/- BcfPerimeter.Critical -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

private theorem finiteFibers (ν : Measure PathSpace) [IsProbabilityMeasure ν]
    {q : PathSpace → Field N} (hl : ∀ z, Lip (q z))
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2)) :
    ∀ᵐ p ∂ν.prod (gaussianReal 0 1), ∀ n : ℕ,
      μHE[N - 1] ((coareaBall N n : Set (X N)) ∩ (q p.1) ⁻¹' {p.2}) ≠ ∞ := by
  filter_upwards [jointExact ν false hl hm] with p hp
  intro n
  exact (hp n).1.symm.trans_ne (hp n).2

private theorem nullSections (ν : Measure PathSpace) {S : Set (PathSpace × ℝ)}
    (hs : NullMeasurableSet S (ν.prod (gaussianReal 0 1)))
    (h : ∀ z, ∀ᵐ a : ℝ, (z,a) ∈ S) :
    ∀ᵐ p ∂ν.prod (gaussianReal 0 1), p ∈ S := by
  rw [ae_iff]
  change (ν.prod (gaussianReal 0 1)) Sᶜ = 0
  rw [Measure.prod_apply₀ hs.compl]
  have hz : (fun z => gaussianReal 0 1 (Prod.mk z ⁻¹' Sᶜ)) = fun _ => 0 := by
    funext z
    exact ae_iff.mp ((gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le (h z))
  rw [hz, lintegral_zero]

private theorem measurablePart (ν : Measure PathSpace) [IsProbabilityMeasure ν]
    {q : PathSpace → Field N} (hl : ∀ z, Lip (q z))
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2))
    (E : Set (PathSpace × X N)) (hE : MeasurableSet E) :
    AEMeasurable (fun p : PathSpace × ℝ =>
      μHE[N - 1] (((q p.1) ⁻¹' {p.2}) ∩ Prod.mk p.1 ⁻¹' E)) (ν.prod (gaussianReal 0 1)) := by
  have hw : Measurable (E.indicator (1 : PathSpace × X N → ℝ≥0∞)) :=
    measurable_const.indicator hE
  apply (measurableFiberIntegral ν (gaussianReal 0 1) (fun z => (hl z).continuous) hm
    (finiteFibers ν hl hm) hw).congr
  filter_upwards with p
  have hset : MeasurableSet (Prod.mk p.1 ⁻¹' E) := (measurable_const.prodMk measurable_id) hE
  have hw' : (fun x => E.indicator (1 : PathSpace × X N → ℝ≥0∞) (p.1,x)) =
      (Prod.mk p.1 ⁻¹' E).indicator 1 := by ext x; rfl
  rw [hw', lintegral_indicator_one hset, Measure.restrict_apply hset, inter_comm]

theorem jointCritical (ν : Measure PathSpace) [IsProbabilityMeasure ν]
    {q : PathSpace → Field N} (hl : ∀ z, Lip (q z))
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2)) :
    ∀ᵐ p ∂ν.prod (gaussianReal 0 1),
      μHE[N - 1] (((q p.1) ⁻¹' {p.2}) ∩ {x | gradient (q p.1) x = 0}) = 0 := by
  have h := measurablePart ν hl hm {u | gradient (q u.1) u.2 = 0}
    (measurableSet_eq_fun (measurableGradient hl hm) measurable_const)
  have he := nullMeasurableSet_eq_fun h (aemeasurable_const (b := 0))
  have eq (z : PathSpace) :
      Prod.mk z ⁻¹' {u : PathSpace × X N | gradient (q u.1) u.2 = 0} =
        {x | gradient (q z) x = 0} := by ext x; rfl
  simp only [eq] at he
  let S := {p : PathSpace × ℝ |
    μHE[N - 1] (((q p.1) ⁻¹' {p.2}) ∩ {x | gradient (q p.1) x = 0}) = 0}
  have hz (z : PathSpace) : ∀ᵐ a : ℝ, (z,a) ∈ S := by
    simp only [S, mem_ofPred_eq]
    exact aeLevelCritical (hl z)
  have hv := nullSections ν (S := S) he hz
  simp only [S, mem_ofPred_eq] at hv
  exact hv

theorem measurableLevelIntegral (ν : Measure PathSpace) [IsProbabilityMeasure ν]
    {ψ : Field N} (hψ : NormData ψ) {q : PathSpace → Field N} (hl : ∀ z, Lip (q z))
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2))
    {O : Set (X N)} (hO : MeasurableSet O) :
    AEMeasurable (fun p : PathSpace × ℝ => levelIntegral ψ (q p.1) O p.2)
      (ν.prod (gaussianReal 0 1)) := by
  let w := {p : PathSpace × X N | p.2 ∈ O}.indicator
    (fun p => normWeight ψ (q p.1) p.2)
  have hw : Measurable w := (measurableNormWeight hψ hl hm).indicator (measurable_snd hO)
  apply (measurableFiberIntegral ν (gaussianReal 0 1) (fun z => (hl z).continuous) hm
    (finiteFibers ν hl hm) hw).congr
  filter_upwards with p
  have hw' : (fun x => w (p.1,x)) = O.indicator (normWeight ψ (q p.1)) := by ext x; rfl
  rw [hw', setLIntegral_indicator hO]
  rfl

end BCF
end
end

/- BcfPerimeter.Coarea -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem gradientBound {ψ q : Field N} {k : ℝ} (hψ : NormData ψ) (hk : 0 < k)
    (hq : ∀ x y, |q x - q y| ≤ polar ψ (x-y) / k) (x : X N) :
    ψ (gradient q x) ≤ k⁻¹ := by
  by_cases hd : DifferentiableAt ℝ q x
  · have hσ := hψ.polar_norm
    rw [← hψ.bipolar_eq]
    refine csSup_le ⟨_, 0, ((hσ.2.1 0).mpr rfl).trans_le zero_le_one, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [real_inner_comm, inner_gradient_left]
    apply le_of_tendsto (hd.hasFDerivAt.hasLineDerivAt p).tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [smul_eq_mul, inv_mul_le_iff₀ ht']
    refine (le_abs_self _).trans ((hq (x + t • p) x).trans ?_)
    rw [add_sub_cancel_left, hσ.2.2.1, abs_of_pos ht', div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht'.le hp) (inv_nonneg.mpr hk.le)
  · rw [gradient_eq_zero_of_not_differentiableAt hd, (hψ.2.1 0).mpr rfl]
    exact inv_nonneg.mpr hk.le

theorem weightedCoarea {ψ q : Field N} (hψ : NormData ψ) (hl : Lip q)
    {O : Set (X N)} (hO : MeasurableSet O) :
    (∫⁻ a, levelIntegral ψ q O a ∂gaussianReal 0 1) =
      ∫⁻ x in O, gaussianPDF 0 1 (q x) * ENNReal.ofReal (ψ (gradient q x)) := by
  obtain ⟨_, hq⟩ := hl
  have hn : Measurable (normWeight ψ q) := by
    have hg := TauCeti.measurable_gradient q
    exact (hψ.continuous.measurable.comp (hg.norm.inv.smul hg)).ennreal_ofReal
  let w := fun x => gaussianPDF 0 1 (q x) * normWeight ψ q x
  have hw : Measurable w :=
    ((measurable_gaussianPDF 0 1).comp hq.continuous.measurable).mul hn
  have hco := hq.locallyLipschitz.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    hO.nullMeasurableSet hw.aemeasurable
  have hd : Module.finrank ℝ (X N) = N := finrank_euclideanSpace_fin
  rw [hd, Module.finrank_self] at hco
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul_non_measurable volume (measurable_gaussianPDF 0 1)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  refine Eq.trans ?_ (hco.symm.trans ?_)
  · apply lintegral_congr_ae
    refine Eventually.of_forall fun a => ?_
    change gaussianPDF 0 1 a * levelIntegral ψ q O a = _
    rw [levelIntegral, ← lintegral_const_mul _ hn]
    apply lintegral_congr_ae
    have hs : MeasurableSet (O ∩ q ⁻¹' {a}) :=
      hO.inter (hq.continuous.measurable (measurableSet_singleton a))
    filter_upwards [ae_restrict_mem hs] with x hx
    have he : q x = a := hx.2
    simp only [w, he]
  · apply lintegral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only [w, normWeight]
    rw [ContinuousLinearMap.normDet_adjoint_eq_norm, ← TauCeti.norm_gradient_eq_norm_fderiv,
      mul_left_comm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    by_cases hz : gradient q x = 0
    · simp [hz, (hψ.2.1 0).mpr rfl]
    · have hp := norm_pos_iff.mpr hz
      rw [hψ.2.2.1, abs_of_pos (inv_pos.mpr hp), mul_inv_cancel_left₀ hp.ne']

end BCF
end
end

/- BcfPerimeter.Cuts -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem lipRealCut {q : X N → EReal} {σ : Field N} {k : ℝ}
    (hσ : NormData σ) (hk : 0 < k) (hc : CutCases σ k q) :
    ∀ x y, |(q x).toReal - (q y).toReal| ≤ σ (x - y) / k := by
  intro x y
  rcases hc with h | h | ⟨r, hr, hbound⟩
  · simpa [h] using div_nonneg (hσ.1 (x-y)) hk.le
  · simpa [h] using div_nonneg (hσ.1 (x-y)) hk.le
  · simpa only [hr, EReal.toReal_coe] using hbound x y

theorem regularCut (hN : 2 ≤ N) (ν : Measure PathSpace) [IsProbabilityMeasure ν]
    (closed : Bool) {q : PathSpace → X N → EReal} {σ : Field N} {k : ℝ}
    (hσ : NormData σ) (hk : 0 < k) (hc : ∀ z, CutCases σ k (q z))
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2)) :
    ∀ᵐ p ∂ν.prod (gaussianReal 0 1), regularBoundary (cutPhase closed (q p.1) p.2) := by
  let r (z : PathSpace) (x : X N) := (q z x).toReal
  have hl (z) : Lip (r z) :=
    hσ.lip_of_bound (K := k⁻¹) (inv_nonneg.mpr hk.le) fun x y => by
      simpa only [div_eq_mul_inv, mul_comm] using lipRealCut hσ hk (hc z) x y
  have hr : Measurable (fun p : PathSpace × X N => r p.1 p.2) := hm.ereal_toReal
  filter_upwards [jointBoundary hN ν closed hl hr] with p hp
  rcases hc p.1 with h | h | ⟨u, hu, _⟩
  · have eq : cutPhase closed (q p.1) p.2 = univ := by
      cases closed <;> ext x <;> simp [cutPhase, h]
    rw [eq]
    refine ⟨⟨locallyIntegrableOn_indicator_const MeasurableSet.univ.nullMeasurableSet (1 : ℝ),
      fun K _ => ⟨⊤, subset_univ _, by simp [perimeter_univ]⟩⟩, ?_⟩
    simp [red, reducedBoundary_univ, CountablyRectifiable.empty]
  · have eq : cutPhase closed (q p.1) p.2 = ∅ := by
      cases closed <;> ext x <;> simp [cutPhase, h]
    rw [eq]
    refine ⟨⟨locallyIntegrableOn_indicator_const MeasurableSet.empty.nullMeasurableSet (1 : ℝ),
      fun K _ => ⟨⊤, subset_univ _, by simp [perimeter_empty]⟩⟩, ?_⟩
    simp [red, reducedBoundary_empty, CountablyRectifiable.empty]
  · have eq : cutPhase closed (q p.1) p.2 = levelPhase closed (r p.1) p.2 := by
      cases closed <;> ext x <;> simp [cutPhase, levelPhase, r, hu]
    rw [eq]
    exact hp.1

theorem randomBoundary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hN : 2 ≤ N) {ν : Measure PathSpace} [IsProbabilityMeasure ν]
    {Z : Ω → PathSpace} {A : Ω → ℝ}
    (hlaw : HasLaw (fun w => (Z w, A w)) (ν.prod (gaussianReal 0 1)) μ)
    (closed : Bool) {q : PathSpace → X N → EReal} {σ : Field N} {k : ℝ}
    (hσ : NormData σ) (hk : 0 < k) (hc : ∀ z, CutCases σ k (q z))
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2))
    {F : Ω → Set (X N)} (he : ∀ᵐ w ∂μ, F w = cutPhase closed (q (Z w)) (A w)) :
    ∀ᵐ w ∂μ, regularBoundary (F w) := by
  filter_upwards [he, hlaw.ae (regularCut hN ν closed hσ hk hc hm)] with w hw hp
  rw [hw]
  exact hp

end BCF
end
end

/- BcfPerimeter.Area -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem conditionalCoarea (hN : 2 ≤ N) (ν : Measure PathSpace) [IsProbabilityMeasure ν]
    (closed : Bool) {ψ : Field N} (hψ : NormData ψ)
    {q : PathSpace → X N → EReal} {k : ℝ} (hk : 0 < k)
    (hc : ∀ z, CutCases (polar ψ) k (q z))
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2))
    {O : Set (X N)} (hO : MeasurableSet O) :
    AEMeasurable (fun p : PathSpace × ℝ => anisoPerimeter ψ (cutPhase closed (q p.1) p.2) O)
        (ν.prod (gaussianReal 0 1)) ∧
    ∀ z, (∫⁻ a, anisoPerimeter ψ (cutPhase closed (q z) a) O ∂gaussianReal 0 1) =
      ∫⁻ x in O, gaussianPDF 0 1 (q z x).toReal *
        ENNReal.ofReal (ψ (gradient (fun y => (q z y).toReal) x)) := by
  let r (z : PathSpace) (x : X N) := (q z x).toReal
  have hl (z) : Lip (r z) :=
    hψ.polar_norm.lip_of_bound (K := k⁻¹) (inv_nonneg.mpr hk.le) fun x y => by
      simpa only [div_eq_mul_inv, mul_comm] using lipRealCut hψ.polar_norm hk (hc z) x y
  have hr : Measurable (fun p : PathSpace × X N => r p.1 p.2) := hm.ereal_toReal
  have eq (z : PathSpace) (a : ℝ)
      (hgood : regularBoundary (levelPhase closed (r z) a) ∧
        μHE[N - 1] (((r z) ⁻¹' {a}) \ red (levelPhase closed (r z) a)) = 0)
      (hcrit : μHE[N - 1] (((r z) ⁻¹' {a}) ∩ {x | gradient (r z) x = 0}) = 0) :
      anisoPerimeter ψ (cutPhase closed (q z) a) O = levelIntegral ψ (r z) O a := by
    rcases hc z with h | h | ⟨u, hu, _⟩
    · have htop : cutPhase closed (q z) a = univ := by
        cases closed <;> ext x <;> simp [cutPhase, h]
      rw [htop]
      simp [anisoPerimeter, red, reducedBoundary_univ, levelIntegral, normWeight,
        r, h, gradient, (hψ.2.1 0).mpr rfl]
    · have hbot : cutPhase closed (q z) a = ∅ := by
        cases closed <;> ext x <;> simp [cutPhase, h]
      rw [hbot]
      simp [anisoPerimeter, red, reducedBoundary_empty, levelIntegral, normWeight,
        r, h, gradient, (hψ.2.1 0).mpr rfl]
    · have he : cutPhase closed (q z) a = levelPhase closed (r z) a := by
        cases closed <;> ext x <;> simp [cutPhase, levelPhase, r, hu]
      rw [he]
      exact levelIntegralEq hN hψ (hl z) closed hgood.1 hgood.2 hcrit hO
  constructor
  · apply (measurableLevelIntegral ν hψ hl hr hO).congr
    filter_upwards [jointBoundary hN ν closed hl hr, jointCritical ν hl hr] with p hp hcrit
    exact (eq p.1 p.2 hp hcrit).symm
  · intro z
    refine Eq.trans ?_ (weightedCoarea hψ (hl z) hO)
    apply lintegral_congr_ae
    apply (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
    filter_upwards [phaseBoundary hN (hl z) closed, aeLevelCritical (hl z)] with a ha hcrit
    exact eq z a ha hcrit

end BCF
end
end

/- BcfPerimeter.Mass -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem gaussCDF_coe (x : ℝ) : gaussCDF x = cdf (gaussianReal 0 1) x := by
  rw [cdf_eq_real]
  simp [gaussCDF, Iic]

theorem gaussCDF_top : gaussCDF ⊤ = 1 := by
  simp [gaussCDF]

theorem gaussCDF_bot : gaussCDF ⊥ = 0 := by
  simp [gaussCDF]

theorem measurableGaussCDF : Measurable gaussCDF := by
  apply EReal.measurable_of_measurable_real
  simp_rw [gaussCDF_coe]
  exact (cdf (gaussianReal 0 1)).mono.measurable

theorem gaussCDF_mem (e : EReal) : gaussCDF e ∈ Icc (0 : ℝ) 1 := by
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem occupationFormula {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure PathSpace} [IsProbabilityMeasure ν]
    {Z : Ω → PathSpace} {A : Ω → ℝ}
    (hlaw : HasLaw (fun w => (Z w, A w)) (ν.prod (gaussianReal 0 1)) μ)
    (closed : Bool) {q : PathSpace → X N → EReal}
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2))
    {F : Ω → Set (X N)} (he : ∀ᵐ w ∂μ, F w = cutPhase closed (q (Z w)) (A w)) (x : X N) :
    occupation μ F x = ∫ z, gaussCDF (q z x) ∂ν := by
  let S := {p : PathSpace × ℝ | x ∈ cutPhase closed (q p.1) p.2}
  have hs : MeasurableSet S := by
    have hu : Measurable (fun p : PathSpace × ℝ => q p.1 x) :=
      hm.comp (measurable_fst.prodMk measurable_const)
    unfold S cutPhase
    cases closed
    · exact measurableSet_lt (measurable_coe_real_ereal.comp measurable_snd) hu
    · exact measurableSet_le (measurable_coe_real_ereal.comp measurable_snd) hu
  have heq : {ω | x ∈ F ω} =ᵐ[μ] {ω | (Z ω, A ω) ∈ S} := by
    filter_upwards [he] with ω hω
    change x ∈ F ω ↔ x ∈ cutPhase closed (q (Z ω)) (A ω)
    rw [hω]
  change μ.real _ = _
  rw [measureReal_congr heq, hlaw.measureReal_eq (p := fun p => p ∈ S) hs]
  change (ν.prod (gaussianReal 0 1)).real S = _
  rw [← integral_indicator_one hs, integral_prod (S.indicator 1) ((integrable_const (1 : ℝ)).indicator hs)]
  apply integral_congr_ae
  filter_upwards with z
  have hs' : MeasurableSet (Prod.mk z ⁻¹' S) := (measurable_const.prodMk measurable_id) hs
  have hslice : (fun a => S.indicator (1 : PathSpace × ℝ → ℝ) (z,a)) =
      (Prod.mk z ⁻¹' S).indicator 1 := by ext a; rfl
  rw [hslice, integral_indicator_one hs']
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  apply measureReal_congr
  change {a : ℝ | x ∈ cutPhase closed (q z) a} =ᵐ[gaussianReal 0 1]
    {a : ℝ | (a : EReal) ≤ q z x}
  cases closed
  · simp only [cutPhase, Bool.false_eq_true, ite_false, mem_ofPred_eq]
    generalize q z x = e
    induction e using EReal.rec with
    | bot => simp
    | top => simp
    | coe r =>
      simp only [EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff]
      exact Iio_ae_eq_Iic
  · filter_upwards with a
    rfl

end BCF
end
end

/- BcfPerimeter.Jensen -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem profileJensen (ν : Measure PathSpace) [IsProbabilityMeasure ν]
    {u : PathSpace → EReal} (hu : Measurable u) :
    (∫⁻ z, ENNReal.ofReal (Probability.gaussianIsoperimetricProfile (gaussCDF (u z))) ∂ν) ≤
      ENNReal.ofReal (Probability.gaussianIsoperimetricProfile (∫ z, gaussCDF (u z) ∂ν)) := by
  let f := fun z => gaussCDF (u z)
  have hm : Measurable f := measurableGaussCDF.comp hu
  have hf (z) : f z ∈ Icc (0 : ℝ) 1 := gaussCDF_mem (u z)
  have hi : Integrable f ν := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf z).1]
    exact (hf z).2
  have hc := Probability.continuous_gaussianIsoperimetricProfile
  have hg : Integrable (Probability.gaussianIsoperimetricProfile ∘ f) ν := by
    refine Integrable.of_bound (hc.measurable.comp hm).aestronglyMeasurable
      (gaussianPDFReal 0 1 0) (Eventually.of_forall fun z => ?_)
    rw [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (Probability.gaussianIsoperimetricProfile_nonneg _)]
    exact Probability.gaussianIsoperimetricProfile_le _
  have hj := Probability.strictConcaveOn_gaussianIsoperimetricProfile.concaveOn.le_map_integral
    hc.continuousOn isClosed_Icc (Eventually.of_forall hf) hi hg
  have he := ofReal_integral_eq_lintegral_ofReal hg
    (Eventually.of_forall fun z => Probability.gaussianIsoperimetricProfile_nonneg (f z))
  exact he.symm.trans_le (ENNReal.ofReal_le_ofReal hj)

theorem profileCap (p : Field N) {k : ℝ} (hk : 0 < k) (O : Set (X N)) :
    ENNReal.ofReal k⁻¹ *
        (∫⁻ x in O, ENNReal.ofReal (Probability.gaussianIsoperimetricProfile (p x))) ≤
      volume O / ENNReal.ofReal (Real.sqrt (2 * Real.pi) * k) := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)
  have hb (x : X N) :
      Probability.gaussianIsoperimetricProfile (p x) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    simpa [gaussianPDFReal_def] using Probability.gaussianIsoperimetricProfile_le (p x)
  calc
    _ ≤ ENNReal.ofReal k⁻¹ *
        (∫⁻ _ in O, ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹) :=
      mul_le_mul_right (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hb x)) _
    _ = _ := by
      rw [setLIntegral_const, ← mul_assoc, ENNReal.div_eq_inv_mul,
        ← ENNReal.ofReal_inv_of_pos (mul_pos hs hk), mul_inv_rev,
        ENNReal.ofReal_mul (inv_pos.mpr hk).le]

end BCF
end
end

/- BcfPerimeter.Estimate -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

private theorem cutDensityBound {ψ : Field N} {k : ℝ} {q : X N → EReal}
    (hψ : NormData ψ) (hk : 0 < k) (hc : CutCases (polar ψ) k q) (x : X N) :
    gaussianPDF 0 1 (q x).toReal * ENNReal.ofReal (ψ (gradient (fun y => (q y).toReal) x)) ≤
    ENNReal.ofReal k⁻¹ * ENNReal.ofReal (Probability.gaussianIsoperimetricProfile (gaussCDF (q x))) := by
  have hb := gradientBound hψ hk (q := fun y => (q y).toReal)
    (lipRealCut hψ.polar_norm hk hc) x
  rcases hc with h | h | ⟨u, hu, _⟩
  · simp [h, (hψ.2.1 0).mpr rfl]
  · simp [h, (hψ.2.1 0).mpr rfl]
  · rw [mul_comm, hu x, gaussCDF_coe, Probability.gaussianIsoperimetricProfile_cdf,
      EReal.toReal_coe, gaussianPDF_def]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) _

theorem perimeterEstimate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure PathSpace} [IsProbabilityMeasure ν]
    {Z : Ω → PathSpace} {A : Ω → ℝ}
    (hlaw : HasLaw (fun w => (Z w, A w)) (ν.prod (gaussianReal 0 1)) μ)
    (closed : Bool) {q : PathSpace → X N → EReal} {ψ : Field N} {k : ℝ}
    (hN : 2 ≤ N) (hψ : NormData ψ) (hk : 0 < k)
    (hc : ∀ z, CutCases (polar ψ) k (q z))
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2))
    {F : Ω → Set (X N)} (he : ∀ᵐ w ∂μ, F w = cutPhase closed (q (Z w)) (A w)) :
    perimeterBounds μ ψ k F := by
  intro O hO
  obtain ⟨hmeas, hco⟩ := conditionalCoarea hN ν closed hψ hk hc hm hO.measurableSet
  let L (p : PathSpace × ℝ) := anisoPerimeter ψ (cutPhase closed (q p.1) p.2) O
  have heq : (fun ω => anisoPerimeter ψ (F ω) O) =ᵐ[μ] L ∘ (fun w => (Z w, A w)) := by
    filter_upwards [he] with ω hω
    dsimp only [Function.comp_apply, L]
    rw [hω]
  refine ⟨hlaw.aemeasurable_of_ae_eq_comp hmeas heq, ?_, profileCap _ hk O⟩
  rw [lintegral_congr_ae heq]
  refine (hlaw.lintegral_comp hmeas).trans_le ?_
  rw [lintegral_prod L hmeas]
  let I := Probability.gaussianIsoperimetricProfile
  let W (z : PathSpace) (x : X N) := ENNReal.ofReal (I (gaussCDF (q z x)))
  have hw : Measurable (Function.uncurry W) :=
    (Probability.continuous_gaussianIsoperimetricProfile.measurable.comp
      (measurableGaussCDF.comp hm)).ennreal_ofReal
  let K := ENNReal.ofReal k⁻¹
  have hK : K ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ z, ∫⁻ x in O, K * W z x ∂volume ∂ν := by
      apply lintegral_mono
      intro z
      dsimp only [L]
      rw [hco]
      apply lintegral_mono
      intro x
      exact cutDensityBound hψ hk (hc z) x
    _ = ∫⁻ x in O, ∫⁻ z, K * W z x ∂ν :=
      lintegral_lintegral_swap (f := fun z x => K * W z x)
        (measurable_const.mul hw).aemeasurable
    _ ≤ _ := by
      rw [← lintegral_const_mul' K _ hK]
      apply lintegral_mono
      intro x
      dsimp only
      rw [lintegral_const_mul' K _ hK, occupationFormula hlaw closed hm he x]
      exact mul_le_mul_right (profileJensen ν
        (hm.comp (measurable_id.prodMk (measurable_const (a := x))))) K

end BCF
end
end

/- BcfPerimeter.Tangent -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem gaussianTangent (s b d : ℝ) (hd : 0 ≤ d) :
    cdf (gaussianReal 0 1) (s + d) ≤ cdf (gaussianReal 0 1) (b + d) +
      Real.exp (-(d*b) - d^2/2) * (cdf (gaussianReal 0 1) s - cdf (gaussianReal 0 1) b) := by
  let L := fun x : ℝ => Real.exp (-(d*x) - d^2/2)
  have hL : Antitone L := by
    intro x y hxy
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hxy hd])
  have hshift (x : ℝ) : gaussianPDFReal 0 1 (x+d) = L x * gaussianPDFReal 0 1 x := by
    simp only [L, gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
    rw [show -(x+d)^2 / 2 = -(d*x) - d^2/2 + -x^2/2 by ring, Real.exp_add, mul_left_comm]
  let F := fun x : ℝ => cdf (gaussianReal 0 1) (x+d) - L b * cdf (gaussianReal 0 1) x
  have hder (x : ℝ) :
      HasDerivAt F (L x * gaussianPDFReal 0 1 x - L b * gaussianPDFReal 0 1 x) x := by
    have hc := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    rw [← hshift x]
    exact ((hc (x+d)).comp_add_const x d).sub ((hc x).const_mul (L b))
  have hf : Differentiable ℝ F := fun x => (hder x).differentiableAt
  have hle : F s ≤ F b := by
    rcases le_total s b with hsb | hbs
    · have hmono : MonotoneOn F (Iic b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Iic _) hf.continuous.continuousOn
          hf.differentiableOn ?_
        intro x hx
        have hxb : x ∈ Iic b := interior_subset hx
        rw [(hder x).deriv]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hL hxb) (gaussianPDFReal_nonneg _ _ _))
      exact hmono hsb (mem_Iic.mpr le_rfl) hsb
    · have hanti : AntitoneOn F (Ici b) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuous.continuousOn
          hf.differentiableOn ?_
        intro x hx
        have hbx : x ∈ Ici b := interior_subset hx
        rw [(hder x).deriv]
        exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (hL hbx) (gaussianPDFReal_nonneg _ _ _))
      exact hanti (mem_Ici.mpr le_rfl) hbs hbs
  dsimp only [F, L] at hle
  linarith only [hle]

theorem gaussianCentered (q u : ℝ) (hu : 0 ≤ u) :
    (gaussianReal 0 1).real (Icc (q-u) (q+u)) ≤ 2 * cdf (gaussianReal 0 1) u - 1 := by
  have ht := gaussianTangent (q-u) (-u) (2*u) (by linarith only [hu])
  rw [show q-u+2*u = q+u by ring, show -u+2*u = u by ring,
      show -(2*u * -u) - (2*u)^2/2 = 0 by ring, Real.exp_zero, one_mul,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at ht
  rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
    (show q-u ≤ q+u by linarith only [hu]) Ioo_subset_Icc_self Set.Subset.rfl]
  simp only [NNReal.coe_one, Real.sqrt_one, div_one, sub_zero]
  linarith only [ht]

end BCF
end
end

/- BcfPerimeter.Tube -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem boundaryTube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure PathSpace} [IsProbabilityMeasure ν]
    {Z : Ω → PathSpace} {A : Ω → ℝ}
    (hlaw : HasLaw (fun w => (Z w, A w)) (ν.prod (gaussianReal 0 1)) μ)
    (closed : Bool) {q : PathSpace → X N → EReal} {σ : Field N} {k : ℝ}
    (hσ : NormData σ) (hk : 0 < k) (hc : ∀ z, CutCases σ k (q z))
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2))
    {F : Ω → Set (X N)} (he : ∀ᵐ w ∂μ, F w = cutPhase closed (q (Z w)) (A w))
    (x : X N) (r : ℝ) (hr : 0 ≤ r) :
    μ.real {ω | ed σ (frontier (F ω)) x ≤ ENNReal.ofReal r} ≤
      2 * cdf (gaussianReal 0 1) (r/k) - 1 := by
  let u := r / k
  have hu : 0 ≤ u := div_nonneg hr hk.le
  let E := {p : PathSpace × ℝ |
    ((p.2 - u : ℝ) : EReal) ≤ q p.1 x ∧ q p.1 x ≤ ((p.2 + u : ℝ) : EReal)}
  have hE : MeasurableSet E := by
    have hq : Measurable (fun p : PathSpace × ℝ => q p.1 x) :=
      hm.comp (measurable_fst.prodMk measurable_const)
    exact (measurableSet_le (measurable_snd.sub (measurable_const (a := u))).coe_real_ereal hq).inter
      (measurableSet_le hq (measurable_snd.add (measurable_const (a := u))).coe_real_ereal)
  have hsub : {ω | ed σ (frontier (F ω)) x ≤ ENNReal.ofReal r} ≤ᵐ[μ]
      {ω | (Z ω, A ω) ∈ E} := by
    filter_upwards [he] with ω hω
    intro ht
    change ed σ (frontier (F ω)) x ≤ ENNReal.ofReal r at ht
    rw [hω] at ht
    let P := frontier (cutPhase closed (q (Z ω)) (A ω))
    have hne : P.Nonempty := by
      rcases P.eq_empty_or_nonempty with h | h
      · change ed σ P x ≤ ENNReal.ofReal r at ht
        rw [h, ed_empty] at ht
        exact (ENNReal.ofReal_ne_top (top_unique ht)).elim
      · exact h
    have hcont := (hc (Z ω)).continuous hσ hk
    have hboundary : P ⊆ {y | (A ω : EReal) = q (Z ω) y} := by
      unfold P cutPhase
      cases closed
      · exact frontier_lt_subset_eq continuous_const hcont
      · exact frontier_le_subset_eq continuous_const hcont
    obtain ⟨y, hy⟩ := hne
    have heq : (A ω : EReal) = q (Z ω) y := hboundary hy
    rcases hc (Z ω) with htop | hbot | ⟨f, hf, hlip⟩
    · exact (EReal.coe_ne_top _ (heq.trans (htop y))).elim
    · exact (EReal.coe_ne_bot _ (heq.trans (hbot y))).elim
    · have hdist : |f x - A ω| * k ≤ (ed σ P x).toReal := by
        refine le_ed_toReal ⟨y, hy⟩ fun z hz => ?_
        have ha : (A ω : EReal) = q (Z ω) z := hboundary hz
        rw [EReal.coe_eq_coe_iff.mp (ha.trans (hf z))]
        exact (le_div_iff₀ hk).mp (hlip x z)
      have hd : |f x - A ω| ≤ u :=
        (le_div_iff₀ hk).mpr (hdist.trans (ENNReal.toReal_le_of_le_ofReal hr ht))
      change ((A ω - u : ℝ) : EReal) ≤ q (Z ω) x ∧ q (Z ω) x ≤ ((A ω + u : ℝ) : EReal)
      rw [hf, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      obtain ⟨hleft, hright⟩ := abs_le.mp hd
      exact ⟨by linarith only [hleft], by linarith only [hright]⟩
  let b := 2 * cdf (gaussianReal 0 1) u - 1
  have hb : 0 ≤ b := measureReal_nonneg.trans (gaussianCentered 0 u hu)
  have hsection (z : PathSpace) : (gaussianReal 0 1).real (Prod.mk z ⁻¹' E) ≤ b := by
    refine le_trans ?_ (gaussianCentered (q z x).toReal u hu)
    refine measureReal_mono ?_
    intro a ha
    change ((a - u : ℝ) : EReal) ≤ q z x ∧ q z x ≤ ((a + u : ℝ) : EReal) at ha
    generalize q z x = e at ha ⊢
    induction e using EReal.rec with
    | bot => exact (EReal.coe_ne_bot _ (bot_unique ha.1)).elim
    | top => exact (EReal.coe_ne_top _ (top_unique ha.2)).elim
    | coe t =>
      simp only [EReal.coe_le_coe_iff] at ha
      rw [EReal.toReal_coe]
      exact ⟨by linarith only [ha.2], by linarith only [ha.1]⟩
  apply ENNReal.toReal_le_of_le_ofReal hb
  refine (measure_mono_ae hsub).trans ?_
  rw [hlaw.measure_eq (p := fun p => p ∈ E) hE]
  change (ν.prod (gaussianReal 0 1)) E ≤ ENNReal.ofReal b
  rw [Measure.prod_apply hE]
  calc
    _ ≤ ∫⁻ _ : PathSpace, ENNReal.ofReal b ∂ν := by
      apply lintegral_mono
      intro z
      exact (ofReal_measureReal (measure_ne_top (gaussianReal 0 1) (Prod.mk z ⁻¹' E))).symm.trans_le
        (ENNReal.ofReal_le_ofReal (hsection z))
    _ = _ := by simp

end BCF
end
end

/- BcfPerimeter.TubeEvent -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

private theorem measurableBothSides {Ω : Type*} [MeasurableSpace Ω]
    (V : Ω → Field N) (hc : ∀ ω, Continuous (V ω))
    (hm : ∀ x, Measurable (fun ω => V ω x))
    {S : Set ℝ} (hS : MeasurableSet S) (hdown : ∀ {s t : ℝ}, s ≤ t → t ∈ S → s ∈ S)
    {K : Set (X N)} (hK : IsCompact K) (hne : K.Nonempty) :
    MeasurableSet {ω | (K ∩ V ω ⁻¹' S).Nonempty ∧ (K \ V ω ⁻¹' S).Nonempty} := by
  let T : Ω → C(X N, ℝ) := fun ω => ⟨V ω, hc ω⟩
  have hT : Measurable T := ContinuousMap.measurable_iff_eval.mpr hm
  have he : Continuous (fun p : C(X N, ℝ) × X N => p.1 p.2) := continuous_eval
  have hmin : Measurable (fun ω => sInf (V ω '' K)) :=
    (hK.continuous_sInf (f := fun u : C(X N, ℝ) => ⇑u) he).measurable.comp hT
  have hmax : Measurable (fun ω => sSup (V ω '' K)) :=
    (hK.continuous_sSup (f := fun u : C(X N, ℝ) => ⇑u) he).measurable.comp hT
  have heq : {ω | (K ∩ V ω ⁻¹' S).Nonempty ∧ (K \ V ω ⁻¹' S).Nonempty} =
      ((fun ω => sInf (V ω '' K)) ⁻¹' S) ∩ ((fun ω => sSup (V ω '' K)) ⁻¹' S)ᶜ := by
    ext ω
    obtain ⟨a, ha, ea, hlow⟩ := hK.exists_sInf_image_eq_and_le hne (hc ω).continuousOn
    obtain ⟨b, hb, eb, hhigh⟩ := hK.exists_sSup_image_eq_and_ge hne (hc ω).continuousOn
    change (K ∩ V ω ⁻¹' S).Nonempty ∧ (K \ V ω ⁻¹' S).Nonempty ↔
      sInf (V ω '' K) ∈ S ∧ sSup (V ω '' K) ∉ S
    rw [ea, eb]
    constructor
    · rintro ⟨⟨u, hu, hus⟩, ⟨v, hv, hvs⟩⟩
      exact ⟨hdown (hlow u hu) hus, fun h => hvs (hdown (hhigh v hv) h)⟩
    · exact fun h => ⟨⟨a, ha, h.1⟩, ⟨b, hb, h.2⟩⟩
  rw [heq]
  exact (hS.preimage hmin).inter (hS.preimage hmax).compl

theorem measurableTube {Ω : Type*} [MeasurableSpace Ω] {σ : Field N}
    (hσ : NormData σ) (V : Ω → Field N) (hc : ∀ ω, Continuous (V ω))
    (hm : ∀ x, Measurable (fun ω => V ω x)) (closed : Bool)
    (x : X N) (r : ℝ) (hr : 0 ≤ r) :
    MeasurableSet {ω | ed σ (frontier (if closed then {y | V ω y ≤ 0}
      else {y | V ω y < 0})) x ≤ ENNReal.ofReal r} := by
  let R : ℕ → ℝ := fun n => r + 1 / ((n : ℝ) + 1)
  have hR (n : ℕ) : r < R n := lt_add_of_pos_right _ (by positivity)
  have hlim : Tendsto R atTop (𝓝 r) := by
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add r
  let K : ℕ → Set (X N) := fun n => {y | σ (x - y) ≤ R n}
  have hshape (n : ℕ) : IsCompact (K n) ∧ Convex ℝ (K n) := by
    have hs (y : X N) : σ (y - x) = σ (x - y) := by
      simpa only [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] using
        hσ.2.2.1 (-1) (x - y)
    have heq : K n = {y | polar (polar σ) (y - x) ≤ R n} := by
      ext y
      change σ (x - y) ≤ R n ↔ polar (polar σ) (y - x) ≤ R n
      rw [hσ.bipolar_eq, hs]
    rw [heq]
    exact ⟨hσ.polar_norm.compactWulff x (R n), hσ.polar_norm.convexWulff x (R n)⟩
  have hit (E : Set (X N)) : ed σ (frontier E) x ≤ ENNReal.ofReal r ↔
      ∀ n, (K n ∩ E).Nonempty ∧ (K n \ E).Nonempty := by
    constructor
    · intro h n
      have hp := hr.trans_lt (hR n)
      have hlt := h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hp).mpr (hR n))
      unfold ed at hlt
      obtain ⟨y, hy⟩ := iInf_lt_iff.mp hlt
      obtain ⟨hyE, hyR⟩ := iInf_lt_iff.mp hy
      have ho : IsOpen {z | σ (x - z) < R n} :=
        isOpen_lt (hσ.continuous.comp (continuous_const.sub continuous_id)) continuous_const
      have hy' : y ∈ {z | σ (x - z) < R n} := (ENNReal.ofReal_lt_ofReal_iff hp).mp hyR
      rw [frontier_eq_closure_inter_closure] at hyE
      obtain ⟨u, hu, huE⟩ := mem_closure_iff.mp hyE.1 _ ho hy'
      obtain ⟨v, hv, hvE⟩ := mem_closure_iff.mp hyE.2 _ ho hy'
      have hu' : σ (x - u) < R n := hu
      have hv' : σ (x - v) < R n := hv
      exact ⟨⟨u, hu'.le, huE⟩, ⟨v, hv'.le, hvE⟩⟩
    · intro h
      apply ge_of_tendsto' (ENNReal.tendsto_ofReal hlim)
      intro n
      obtain ⟨y, hy, hyE⟩ :=
        (hshape n).2.isPreconnected.inter_frontier_nonempty (h n).1 (h n).2
      exact (ed_le_of_mem σ x hyE).trans (ENNReal.ofReal_le_ofReal hy)
  let S : Set ℝ := if closed then Iic 0 else Iio 0
  have hS : MeasurableSet S := by
    cases closed
    · exact measurableSet_Iio
    · exact measurableSet_Iic
  have hdown : ∀ {s t : ℝ}, s ≤ t → t ∈ S → s ∈ S := by
    cases closed
    · exact fun h ht => lt_of_le_of_lt h ht
    · exact fun h ht => le_trans h ht
  have hphase (ω : Ω) : (if closed then {y | V ω y ≤ 0} else {y | V ω y < 0}) =
      V ω ⁻¹' S := by cases closed <;> rfl
  simp_rw [hphase, hit]
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun n =>
    measurableBothSides V hc hm hS hdown (hshape n).1 ⟨x, ?_⟩
  exact ((hσ.2.1 _).mpr (sub_self x)).trans_le (hr.trans (hR n).le)

end BCF
end
end

/- BcfPerimeter.Occupation -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

private theorem occupationCutTangent {σ : Field N} {k : ℝ} (hσ : NormData σ) (hk : 0 < k)
    {q : X N → EReal} (hc : CutCases σ k q) (x y : X N) (b : ℝ) :
    let d := σ (x-y) / k
    gaussCDF (q x) ≤ cdf (gaussianReal 0 1) (b+d) +
      Real.exp (-(d*b) - d^2/2) * (gaussCDF (q y) - cdf (gaussianReal 0 1) b) := by
  intro d
  have hd : 0 ≤ d := div_nonneg (hσ.1 _) hk.le
  have hend {l : Filter ℝ} [l.NeBot] {u : ℝ}
      (hl : Tendsto (cdf (gaussianReal 0 1)) l (𝓝 u)) :
      u ≤ cdf (gaussianReal 0 1) (b+d) +
        Real.exp (-(d*b) - d^2/2) * (u - cdf (gaussianReal 0 1) b) := by
    refine le_of_tendsto_of_tendsto hl
      (((hl.sub_const _).const_mul _).const_add _) (Eventually.of_forall fun s => ?_)
    exact (monotone_cdf _ (le_add_of_nonneg_right hd)).trans (gaussianTangent s b d hd)
  rcases hc with h | h | ⟨r, hr, hl⟩
  · rw [h x, h y, gaussCDF_top]
    exact hend (tendsto_cdf_atTop _)
  · rw [h x, h y, gaussCDF_bot]
    exact hend (tendsto_cdf_atBot _)
  · rw [hr x, hr y, gaussCDF_coe, gaussCDF_coe]
    have hxy : r x ≤ r y + d := sub_le_iff_le_add'.mp ((le_abs_self _).trans (hl x y))
    exact (monotone_cdf _ hxy).trans (gaussianTangent (r y) b d hd)

theorem occupationProfile {ν : Measure PathSpace} [IsProbabilityMeasure ν]
    {σ p : Field N} {k : ℝ} (hσ : NormData σ) (hk : 0 < k)
    {q : PathSpace → X N → EReal} (hc : ∀ z, CutCases σ k (q z))
    (hm : Measurable (fun u : PathSpace × X N => q u.1 u.2))
    (hp : ∀ x, p x = ∫ z, gaussCDF (q z x) ∂ν) :
    profileBounds σ k p := by
  have hi (x : X N) : Integrable (fun z => gaussCDF (q z x)) ν := by
    have hm' : Measurable (fun z => q z x) := hm.comp (measurable_id.prodMk measurable_const)
    refine Integrable.of_bound (measurableGaussCDF.comp hm').aestronglyMeasurable 1 ?_
    filter_upwards with z
    change ‖gaussCDF (q z x)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussCDF_mem _).1]
    exact (gaussCDF_mem _).2
  have hmem (x : X N) : p x ∈ Icc (0 : ℝ) 1 := by
    rw [hp x]
    refine ⟨integral_nonneg (fun z => (gaussCDF_mem _).1), ?_⟩
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (hi x) (integrable_const (1 : ℝ)) (fun z => (gaussCDF_mem _).2)
  have ht (x y : X N) (b : ℝ) :
      let d := σ (x-y) / k
      p x ≤ cdf (gaussianReal 0 1) (b+d) +
        Real.exp (-(d*b) - d^2/2) * (p y - cdf (gaussianReal 0 1) b) := by
    intro d
    let a := Real.exp (-(d*b) - d^2/2)
    let c := cdf (gaussianReal 0 1) (b+d)
    let e := cdf (gaussianReal 0 1) b
    have ha := ((hi y).sub' (integrable_const e)).const_mul a
    rw [hp x, hp y]
    calc
      _ ≤ ∫ z, c + a * (gaussCDF (q z y) - e) ∂ν :=
        integral_mono (hi x) ((integrable_const c).fun_add ha)
          (fun z => occupationCutTangent hσ hk (hc z) x y b)
      _ = _ := by
        rw [integral_add (integrable_const c) ha, integral_const_mul,
          integral_sub (hi y) (integrable_const e)]
        simp only [integral_const, probReal_univ, one_smul, a, c, e]
  by_cases h0 : ∃ y, p y = 0
  · obtain ⟨y, hy⟩ := h0
    left
    intro x
    refine le_antisymm ?_ (hmem x).1
    refine ge_of_tendsto (tendsto_cdf_atBot (gaussianReal 0 1)) (Eventually.of_forall fun s => ?_)
    have h := ht x y (s - σ (x-y) / k)
    dsimp only at h
    rw [hy, sub_add_cancel] at h
    exact h.trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (cdf_nonneg _ _))))
  have hpos (x : X N) : 0 < p x := lt_of_le_of_ne (hmem x).1 (Ne.symm (not_exists.mp h0 x))
  right
  by_cases h1 : ∀ x, p x = 1
  · exact Or.inl h1
  right
  have hquant (x y : X N) (hy : p y < 1) :
      p x ≤ cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (p y) + σ (x-y) / k) := by
    have h := ht x y ((gaussianReal 0 1).quantile (p y))
    simpa only [TauCeti.Probability.cdf_quantile_gaussianReal 0 one_ne_zero
      (show p y ∈ Ioo (0 : ℝ) 1 from ⟨hpos y, hy⟩), sub_self, mul_zero, add_zero] using h
  obtain ⟨y, hy⟩ := not_forall.mp h1
  have hlt (x : X N) : p x < 1 :=
    (hquant x y (lt_of_le_of_ne (hmem y).2 hy)).trans_lt
      (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _)
  have hdiff (u v : X N) :
      (gaussianReal 0 1).quantile (p u) - (gaussianReal 0 1).quantile (p v) ≤ σ (u-v) / k := by
    apply sub_le_iff_le_add'.mpr
    apply (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.mp
    rw [TauCeti.Probability.cdf_quantile_gaussianReal 0 one_ne_zero
      (show p u ∈ Ioo (0 : ℝ) 1 from ⟨hpos u, hlt u⟩)]
    exact hquant u v (hlt v)
  refine ⟨fun x => ⟨hpos x, hlt x⟩, fun x y => abs_sub_le_iff.mpr ⟨hdiff x y, ?_⟩⟩
  have hsymm : σ (y-x) = σ (x-y) := by
    simpa only [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] using hσ.2.2.1 (-1) (x-y)
  rw [← hsymm]
  exact hdiff y x

end BCF
end
end

/- BcfPerimeter.Phase -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem phaseEstimates {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure PathSpace} [IsProbabilityMeasure ν]
    {Z : Ω → PathSpace} {A : Ω → ℝ}
    (hlaw : HasLaw (fun w => (Z w, A w)) (ν.prod (gaussianReal 0 1)) μ)
    (closed : Bool) {q : PathSpace → X N → EReal} {ψ : Field N} {k : ℝ}
    (hN : 2 ≤ N) (hψ : NormData ψ) (hk : 0 < k)
    (hc : ∀ z, CutCases (polar ψ) k (q z))
    (hm : Measurable (fun p : PathSpace × X N => q p.1 p.2))
    {F : Ω → Set (X N)} (he : ∀ᵐ w ∂μ, F w = cutPhase closed (q (Z w)) (A w))
    (V : Ω → Field N) (hv : ∀ ω, Continuous (V ω)) (hx : ∀ x, Measurable (fun ω => V ω x))
    (hf : ∀ ω, F ω = if closed then {y | V ω y ≤ 0} else {y | V ω y < 0}) :
    (∀ᵐ ω ∂μ, regularBoundary (F ω)) ∧ perimeterBounds μ ψ k F ∧
      tubeBounds μ (polar ψ) k F ∧ profileBounds (polar ψ) k (occupation μ F) := by
  refine ⟨randomBoundary hN hlaw closed hψ.polar_norm hk hc hm he,
    perimeterEstimate hlaw closed hN hψ hk hc hm he, ?_,
    occupationProfile hψ.polar_norm hk hc hm (occupationFormula hlaw closed hm he)⟩
  intro x r hr
  refine ⟨?_, boundaryTube hlaw closed hψ.polar_norm hk hc hm he x r hr⟩
  simp_rw [hf]
  exact measurableTube hψ.polar_norm V hv hx closed x r hr

end BCF
end
end

/- BcfPerimeter.Family12 -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem theorem12Family {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {φ ψ f : Field N} {g : Force N}
    (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (h₁ : CMNP.existsLip φ) (h₂ : CMNP.compare φ) (hcv : CMNP.converges φ ψ)
    (hg : LocalForce (polar ψ) g) (hf : UniformContinuous f) :
    ∃ W : Ω → PathSpace, StronglyMeasurable W ∧ HasLaw W wienerMeasure μ ∧
    (∀ ω, W ω 0 = 0) ∧ (∀ᵐ ω ∂μ, ∀ s, W ω s = B s ω) ∧
    (∃ J, IsSolver φ J) ∧ ∀ J, IsSolver φ J →
    ∃ S : FlowMap N, Continuous S ∧
      (∀ w : PathSpace, GoodPath w → HasLimit (polar ψ) J g f w (S w)) ∧
      ∀ (β M G : ℝ) (t : ℝ≥0), 0 < β → 0 < t → 0 ≤ M →
      (∀ᵐ s ∂(volume.restrict (Icc 0 (t : ℝ))), Bounds (polar ψ) g G M s) →
      (∀ᵐ ω ∂μ, regularBoundary {x | S (β • W ω) (x,t) < 0} ∧
        regularBoundary {x | S (β • W ω) (x,t) ≤ 0}) ∧
      ∀ F : Ω → Set (X N),
        (F = (fun ω => {x | S (β • W ω) (x,t) < 0}) ∨
         F = (fun ω => {x | S (β • W ω) (x,t) ≤ 0})) →
        perimeterBounds μ ψ (β * cWeight M t) F ∧
        tubeBounds μ (polar ψ) (β * cWeight M t) F ∧
        profileBounds (polar ψ) (β * cWeight M t) (occupation μ F) := by
  obtain ⟨W,hm,h0,_,hi,hbrow⟩ := wienerTransfer hB
  have hw : HasLaw W wienerMeasure μ :=
    ⟨hm.measurable.aemeasurable, eq_wienerMeasure_iff_isBrownianReal.mpr hbrow⟩
  refine ⟨W,hm,hw,h0,hi,existsSolver h₁,?_⟩
  intro J hj
  obtain ⟨S,hs,_,hl,h⟩ := lemma41 hN hφ hψ hj h₂ hcv hg hf
  refine ⟨S,hs,fun w hgood => (hl w hgood).1,?_⟩
  intro β M G t hβ ht hM hb
  obtain ⟨H,A,Z,hsplit,hphase,hr,_⟩ := h β M G t t hβ hM ht le_rfl hb
  obtain ⟨_,_,_,_,hz,_,_,hlaw,_⟩ := hsplit
  have : IsProbabilityMeasure (wienerMeasure.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr inferInstance
  have hjoint : HasLaw (fun ω => (Z (W ω), A (W ω)))
      ((wienerMeasure.map Z).prod (gaussianReal 0 1)) μ := hlaw.comp hw
  obtain ⟨hk,_,_,hc,hn,hp⟩ := hphase
  let V (ω : Ω) (x : X N) := S (β • W ω) (x,t)
  have hv (ω : Ω) : Continuous (V ω) :=
    (S (β • W ω)).continuous.comp (continuous_id.prodMk continuous_const)
  have hx (x : X N) : Measurable (fun ω => V ω x) := by
    have hu : Continuous (fun w : PathSpace => S (β • w) (x,t)) :=
      (continuous_eval_const (x,t)).comp (hs.comp (show Continuous (fun w : PathSpace => β • w) by fun_prop))
    exact hu.measurable.comp hm.measurable
  have hneg := phaseEstimates hjoint false hN hψ hk (fun z => (hc z).1) hn
    (F := fun ω => {x | V ω x < 0}) (by
      filter_upwards [hw.ae hr] with ω hω
      apply Set.ext
      intro x
      change S (β • W ω) (x,t) < 0 ↔ _
      rw [hω x]
      exact ((hc (Z (W ω))).2.2.2 (A (W ω)) x).1) V hv hx (fun _ => rfl)
  have hpos := phaseEstimates hjoint true hN hψ hk (fun z => (hc z).2.1) hp
    (F := fun ω => {x | V ω x ≤ 0}) (by
      filter_upwards [hw.ae hr] with ω hω
      apply Set.ext
      intro x
      change S (β • W ω) (x,t) ≤ 0 ↔ _
      rw [hω x]
      exact ((hc (Z (W ω))).2.2.2 (A (W ω)) x).2) V hv hx (fun _ => rfl)
  refine ⟨hneg.1.and hpos.1,?_⟩
  rintro F (rfl | rfl)
  · exact hneg.2
  · exact hpos.2

end BCF
end
end

/- BcfPerimeter.Boundary -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem theorem12Boundary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {φ ψ f : Field N} {g : Force N} {β : ℝ} {t : ℝ≥0}
    (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (h₁ : CMNP.existsLip φ) (h₂ : CMNP.compare φ) (hcv : CMNP.converges φ ψ)
    (hg : LocalForce (polar ψ) g) (hf : UniformContinuous f)
    (hβ : 0 < β) (ht : 0 < t) :
    (∃ J, IsSolver φ J) ∧ ∀ J, IsSolver φ J →
    ∃ (S : FlowMap N) (W : Ω → PathSpace), Continuous S ∧ StronglyMeasurable W ∧
      (∀ w : PathSpace, GoodPath w → HasLimit (polar ψ) J g f w (S w)) ∧
      (∀ ω, W ω 0 = 0) ∧ (∀ᵐ ω ∂μ, ∀ s, W ω s = B s ω) ∧
      (∀ᵐ ω ∂μ, regularBoundary {x | S (β • W ω) (x,t) < 0} ∧
        regularBoundary {x | S (β • W ω) (x,t) ≤ 0}) := by
  refine ⟨existsSolver h₁, ?_⟩
  intro J hj
  obtain ⟨G,M,_,hM,hb⟩ := hg.2 t (NNReal.coe_pos.mpr ht)
  obtain ⟨S,hs,_,hl,h⟩ := lemma41 hN hφ hψ hj h₂ hcv hg hf
  obtain ⟨H,A,Z,hsplit,hphase,hr,_⟩ := h β M G t t hβ hM ht le_rfl hb
  obtain ⟨W,hm,h0,_,hi,hjoint,htwo,_⟩ := phaseTransfer hB hsplit hphase hr
  have : IsProbabilityMeasure (wienerMeasure.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hsplit.2.2.2.2.1.aemeasurable).mpr inferInstance
  obtain ⟨hk,_,_,hc,hn,hp⟩ := hphase
  refine ⟨S,W,hs,hm,fun w hw => (hl w hw).1,h0,hi,?_⟩
  apply Eventually.and
  · apply randomBoundary hN hjoint false hψ.polar_norm hk (fun z => (hc z).1) hn
    filter_upwards [htwo] with ω hω
    exact Set.ext fun x => (hω.2.2 x).1
  · apply randomBoundary hN hjoint true hψ.polar_norm hk (fun z => (hc z).2.1) hp
    filter_upwards [htwo] with ω hω
    exact Set.ext fun x => (hω.2.2 x).2

end BCF
end
end

/- BcfPerimeter.Theorem12 -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem theorem12 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {φ ψ f : Field N} {g : Force N} {β M G : ℝ} {t : ℝ≥0}
    (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (h₁ : CMNP.existsLip φ) (h₂ : CMNP.compare φ) (hcv : CMNP.converges φ ψ)
    (hg : LocalForce (polar ψ) g) (hf : UniformContinuous f)
    (hβ : 0 < β) (ht : 0 < t) (hM : 0 ≤ M)
    (hb : ∀ᵐ s ∂(volume.restrict (Icc 0 (t : ℝ))), Bounds (polar ψ) g G M s) :
    (∃ J, IsSolver φ J) ∧ ∀ J, IsSolver φ J →
    ∃ (S : FlowMap N) (W : Ω → PathSpace), Continuous S ∧ StronglyMeasurable W ∧
      (∀ w : PathSpace, GoodPath w → HasLimit (polar ψ) J g f w (S w)) ∧
      HasLaw W wienerMeasure μ ∧ (∀ ω, W ω 0 = 0) ∧ (∀ᵐ ω ∂μ, ∀ s, W ω s = B s ω) ∧
      (∀ᵐ ω ∂μ, regularBoundary {x | S (β • W ω) (x,t) < 0} ∧
        regularBoundary {x | S (β • W ω) (x,t) ≤ 0}) ∧
      ∀ F : Ω → Set (X N),
        (F = (fun ω => {x | S (β • W ω) (x,t) < 0}) ∨
         F = (fun ω => {x | S (β • W ω) (x,t) ≤ 0})) →
        perimeterBounds μ ψ (β * cWeight M t) F ∧
        tubeBounds μ (polar ψ) (β * cWeight M t) F ∧
        profileBounds (polar ψ) (β * cWeight M t) (occupation μ F) := by
  refine ⟨existsSolver h₁, ?_⟩
  intro J hj
  obtain ⟨S,hs,_,hl,h⟩ := lemma41 hN hφ hψ hj h₂ hcv hg hf
  obtain ⟨H,A,Z,hsplit,hphase,hr,_⟩ := h β M G t t hβ hM ht le_rfl hb
  obtain ⟨W,hm,h0,hw,hi,hjoint,htwo,_⟩ := phaseTransfer hB hsplit hphase hr
  have : IsProbabilityMeasure (wienerMeasure.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hsplit.2.2.2.2.1.aemeasurable).mpr inferInstance
  obtain ⟨hk,_,_,hc,hn,hp⟩ := hphase
  let V (ω : Ω) (x : X N) := S (β • W ω) (x,t)
  have hv (ω : Ω) : Continuous (V ω) :=
    (S (β • W ω)).continuous.comp (continuous_id.prodMk continuous_const)
  have hx (x : X N) : Measurable (fun ω => V ω x) := by
    have hu : Continuous (fun w : PathSpace => S (β • w) (x,t)) :=
      (continuous_eval_const (x,t)).comp (hs.comp (show Continuous (fun w : PathSpace => β • w) by fun_prop))
    exact hu.measurable.comp hm.measurable
  have hneg := phaseEstimates hjoint false hN hψ hk (fun z => (hc z).1) hn
    (F := fun ω => {x | V ω x < 0})
    (htwo.mono fun _ hω => Set.ext fun x => (hω.2.2 x).1) V hv hx (fun _ => rfl)
  have hpos := phaseEstimates hjoint true hN hψ hk (fun z => (hc z).2.1) hp
    (F := fun ω => {x | V ω x ≤ 0})
    (htwo.mono fun _ hω => Set.ext fun x => (hω.2.2 x).2) V hv hx (fun _ => rfl)
  refine ⟨S,W,hs,hm,fun w hgood => (hl w hgood).1,hw,h0,hi,hneg.1.and hpos.1,?_⟩
  rintro F (rfl | rfl)
  · exact hneg.2
  · exact hpos.2

end BCF
end
end

/- BcfFront.Slices -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem sharedSlice {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ ψ : Field N} {g : Force N} {E : Set (X N)}
    {J : Solver N} {S : FlowMap N} {W : Ω → PathSpace}
    (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hcv : CMNP.converges φ ψ)
    (hg : LocalForce (polar ψ) g) (he : Initial (polar ψ) E)
    (hl : ∀ w : PathSpace, GoodPath w → HasLimit (polar ψ) J g (sd (polar ψ) E) w (S w))
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hi : ∀ᵐ ω ∂μ, ∀ s, W ω s = B s ω) (h₁ : CMNP.existsLip φ)
    {β : ℝ} {t : ℝ≥0} (hβ : 0 < β) (ht : 0 < t) :
    ∀ᵐ ω ∂μ, Slice (S (β • W ω)) t := by
  obtain ⟨_,h⟩ := theorem11 μ B β φ ψ g E hN hφ hψ hg he hB hβ h₁ h₂ hcv
  obtain ⟨U,_,⟨D,hD,hprob,hgood⟩,hs⟩ := h J hj
  have hd : ∀ᵐ ω ∂μ, ω ∈ D := mem_ae_iff.mpr ((prob_compl_eq_zero_iff hD).mpr hprob)
  filter_upwards [hd, hi, hs t ht] with ω hω hw hu
  obtain ⟨hp, hev, _⟩ := hgood ω hω
  have heq : ⇑(β • W ω) = (fun s => β * B s ω) := by
    funext s
    change β * W ω s = _
    rw [hw s]
  have hw' : GoodPath (β • W ω : PathSpace) := by
    rw [heq]
    exact hp
  have hx := hl (β • W ω) hw'
  rw [heq] at hx
  rw [hx.unique hev.2.1]
  exact hu

end BCF
end
end

/- BcfFront.Common -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem commonLevelAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ ψ : Field N} {g : Force N} {E : Set (X N)}
    {J : Solver N} {S : FlowMap N} {W : Ω → PathSpace}
    (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hcv : CMNP.converges φ ψ)
    (hg : LocalForce (polar ψ) g) (he : Initial (polar ψ) E)
    (hl : ∀ w : PathSpace, GoodPath w → HasLimit (polar ψ) J g (sd (polar ψ) E) w (S w))
    (hw : HasLaw W wienerMeasure μ) (h0 : ∀ ω, W ω 0 = 0)
    {β M G : ℝ} {t : ℝ≥0} (hβ : 0 < β) (ht : 0 < t) (hM : 0 ≤ M)
    (hb : ∀ᵐ s ∂(volume.restrict (Icc 0 (t : ℝ))), Bounds (polar ψ) g G M s) :
    CommonLevel μ (polar ψ) (β * cWeight M t) E (fun ω x => S (β • W ω) (x,t)) := by
  have hf : UniformContinuous (sd (polar ψ) E) := by
    obtain ⟨_,h⟩ := sd_lip hψ.polar_norm he.1
    exact h.uniformContinuous
  obtain ⟨S',_,_,hl',h⟩ := lemma41 hN hφ hψ hj h₂ hcv hg hf
  obtain ⟨H,A,Z,hsplit,hphase,hr,heq,hbnd⟩ := h β M G t t hβ hM ht le_rfl hb
  obtain ⟨_,_,_,_,hz,_,_,hlaw,_⟩ := hsplit
  have hν : IsProbabilityMeasure (wienerMeasure.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr inferInstance
  have hjoint : HasLaw (fun ω => (Z (W ω), A (W ω)))
      ((wienerMeasure.map Z).prod (gaussianReal 0 1)) μ := hlaw.comp hw
  let T := tiltedValue β t H S'
  let q := fun z => qNeg (T z)
  obtain ⟨_,_,_,hc,hn,_⟩ := hphase
  have hev : ∀ᵐ ω ∂μ, ∀ x,
      (S (β • W ω) (x,t) < 0 ↔ (A (W ω) : EReal) < q (Z (W ω)) x) ∧
      (S (β • W ω) (x,t) ≤ 0 ↔ (A (W ω) : EReal) ≤ q (Z (W ω)) x) ∧
      (S (β • W ω) (x,t) = 0 ↔ q (Z (W ω)) x = (A (W ω) : EReal)) := by
    have hzq := ae_of_ae_map hz.aemeasurable (heq E he rfl)
    filter_upwards [hw.ae hr, hw.ae hzq] with ω hrω hq
    have hp : GoodPath (β • W ω) := by
      refine ⟨(β • W ω : PathSpace).continuous, ?_⟩
      change β * W ω 0 = 0
      rw [h0, mul_zero]
    have hu := (hl (β • W ω) hp).unique (hl' (β • W ω) hp).1
    intro x
    rw [congrFun hu (x,t), hrω x]
    obtain ⟨hneg,hpos⟩ := (hc (Z (W ω))).2.2.2 (A (W ω)) x
    rw [← hq.1] at hpos
    exact ⟨hneg, hpos, hq.2 (A (W ω)) x⟩
  refine ⟨wienerMeasure.map Z,fun ω => Z (W ω),fun ω => A (W ω),q,hν,hjoint,hn,
    fun z => (hc z).1,?_,hev,?_⟩
  · intro hE z
    have hcl : IsClosed E := he.2.1.symm ▸ isClosed_closure
    have hne : (interior E).Nonempty :=
      closure_nonempty_iff.mp (he.2.1 ▸ he.1.1)
    exact ((hbnd E hE hcl hne rfl).2.2 z).1
  · apply occupationFormula hjoint false hn
    filter_upwards [hev] with ω hω
    exact Set.ext fun x => (hω x).1

end BCF
end
end

/- BcfFront.Frontiers -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem frontiersOfClosures {v : Field N} (hc : Continuous v) (hs : Closures v) :
    {x | v x = 0} = frontier {x | v x < 0} ∧
    {x | v x = 0} = frontier {x | v x ≤ 0} := by
  have hn : IsOpen {x | v x < 0} := isOpen_lt hc continuous_const
  have hp : IsOpen {x | 0 < v x} := isOpen_lt continuous_const hc
  have he : {x | v x ≤ 0}ᶜ = {x | 0 < v x} := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_le]
  constructor
  · rw [hn.frontier_eq, hs.1]
    ext x
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt, le_antisymm_iff]
  · rw [← frontier_compl, he, hp.frontier_eq, hs.2]
    ext x
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt, le_antisymm_iff]
    exact and_comm

theorem volumeFrontierZero {F : Set (X N)} (hN : 2 ≤ N) (hF : regularBoundary F) :
    volume (frontier F) = 0 := by
  have he := measure_symmDiff_eq_zero_iff.mp hF.2.2.2
  have hd : N - 1 < Module.finrank ℝ (X N) := by
    have hdim : Module.finrank ℝ (X N) = N := finrank_euclideanSpace_fin
    omega
  rw [← univ_inter (frontier F), ← Metric.iUnion_closedBall_nat (0 : X N), iUnion_inter]
  apply measure_iUnion_null
  intro n
  obtain ⟨U, hsub, hfin⟩ := hF.1.2 _ (isCompact_closedBall (0 : X N) (n : ℝ))
  apply measure_mono_null (inter_subset_inter_left _ hsub)
  apply volume_eq_zero_of_euclideanHausdorffMeasure_ne_top hd
  rw [measure_congr (EventuallyEqSet.rfl.inter he), perimeterFoundations hN hF.1]
  exact hfin

theorem anisoPerimeterCongr {E F : Set (X N)} (h : E =ᵐ[volume] F)
    (ψ : Field N) (O : Set (X N)) :
    anisoPerimeter ψ E O = anisoPerimeter ψ F O := by
  have ht : E =ᵐ[volume.restrict ((⊤ : Opens (X N)) : Set (X N))] F :=
    ae_restrict_of_ae h
  unfold anisoPerimeter red
  rw [reducedBoundary_congr_ae ht, outerNormal_congr_ae ht]

end BCF
end
end

/- BcfFront.Tube -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem measurableFrontTube {Ω : Type*} [MeasurableSpace Ω] {σ : Field N}
    (hσ : NormData σ) (V : Ω → Field N)
    (hc : ∀ ω, Continuous (V ω)) (hm : ∀ x, Measurable (fun ω => V ω x))
    (x : X N) (r : ℝ) (hr : 0 ≤ r) :
    MeasurableSet {ω | ed σ {y | V ω y = 0} x ≤ ENNReal.ofReal r} := by
  let R : ℕ → ℝ := fun n => r + 1 / ((n : ℝ) + 1)
  have hR (n : ℕ) : r < R n := lt_add_of_pos_right _ (by positivity)
  have hlim : Tendsto R atTop (𝓝 r) := by
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add r
  let K : ℕ → Set (X N) := fun n => {y | σ (x - y) ≤ R n}
  have hK (n : ℕ) : IsCompact (K n) :=
    (Homeomorph.subLeft x).isCompact_preimage.mpr (hσ.compactBall (R n))
  have hne (n : ℕ) : (K n).Nonempty :=
    ⟨x, ((hσ.2.1 _).mpr (sub_self x)).trans_le (hr.trans (hR n).le)⟩
  let T : Ω → C(X N, ℝ) := fun ω => ⟨fun y => |V ω y|, (hc ω).abs⟩
  have hT : Measurable T :=
    ContinuousMap.measurable_iff_eval.mpr fun y => continuous_abs.measurable.comp (hm y)
  have hmin (n : ℕ) : Measurable (fun ω => sInf (T ω '' K n)) := by
    have hev : Continuous (fun p : C(X N, ℝ) × X N => p.1 p.2) := continuous_eval
    exact ((hK n).continuous_sInf (f := fun u : C(X N, ℝ) => ⇑u) hev).measurable.comp hT
  have hzero (ω : Ω) (n : ℕ) :
      sInf (T ω '' K n) = 0 ↔ ∃ y ∈ K n, V ω y = 0 := by
    obtain ⟨a, ha, heq, hle⟩ :=
      (hK n).exists_sInf_image_eq_and_le (hne n) (T ω).continuous.continuousOn
    rw [heq]
    constructor
    · exact fun h => ⟨a, ha, abs_eq_zero.mp h⟩
    · rintro ⟨y, hy, hv⟩
      exact le_antisymm ((hle y hy).trans_eq (abs_eq_zero.mpr hv)) (abs_nonneg _)
  have hit (ω : Ω) : ed σ {y | V ω y = 0} x ≤ ENNReal.ofReal r ↔
      ∀ n, sInf (T ω '' K n) = 0 := by
    constructor
    · intro h n
      have hp := hr.trans_lt (hR n)
      have hlt := h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hp).mpr (hR n))
      unfold ed at hlt
      obtain ⟨y, hy⟩ := iInf_lt_iff.mp hlt
      obtain ⟨hyV, hyR⟩ := iInf_lt_iff.mp hy
      exact (hzero ω n).mpr ⟨y, ((ENNReal.ofReal_lt_ofReal_iff hp).mp hyR).le, hyV⟩
    · intro h
      apply ge_of_tendsto' (ENNReal.tendsto_ofReal hlim)
      intro n
      obtain ⟨y, hy, hv⟩ := (hzero ω n).mp (h n)
      exact (ed_le_of_mem σ x (show y ∈ {z | V ω z = 0} from hv)).trans
        (ENNReal.ofReal_le_ofReal hy)
  simp_rw [hit]
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun n => measurableSet_eq_fun (hmin n) measurable_const

theorem wholeFrontTube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : Field N} {k : ℝ} (hσ : NormData σ) (V : Ω → Field N)
    (hc : ∀ ω, Continuous (V ω)) (hm : ∀ x, Measurable (fun ω => V ω x))
    (he : ∀ᵐ ω ∂μ, {y | V ω y = 0} = frontier {y | V ω y < 0})
    (htube : tubeBounds μ σ k (fun ω => {y | V ω y < 0}))
    (x : X N) (r : ℝ) (hr : 0 ≤ r) :
    MeasurableSet {ω | ed σ {y | V ω y = 0} x ≤ ENNReal.ofReal r} ∧
      μ.real {ω | ed σ {y | V ω y = 0} x ≤ ENNReal.ofReal r} ≤
        2 * cdf (gaussianReal 0 1) (r/k) - 1 := by
  refine ⟨measurableFrontTube hσ V hc hm x r hr, ?_⟩
  have heq : {ω | ed σ {y | V ω y = 0} x ≤ ENNReal.ofReal r} =ᵐ[μ]
      {ω | ed σ (frontier {y | V ω y < 0}) x ≤ ENNReal.ofReal r} := by
    filter_upwards [he] with ω hω
    simp only [hω]
  rw [measureReal_congr heq]
  exact (htube x r hr).2

end BCF
end
end

/- BcfFront.Front -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

private theorem phasesAgree {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : α → ℝ) (hz : μ {x | u x = 0} = 0) :
    {x | u x < 0} =ᵐ[μ] {x | u x ≤ 0} := by
  have hn : ∀ᵐ x ∂μ, u x ≠ 0 := by
    simpa only [ae_iff, not_not] using hz
  filter_upwards [hn] with x hx
  exact (show u x < 0 ↔ u x ≤ 0 from ⟨le_of_lt, fun h => lt_of_le_of_ne h hx⟩)

theorem identifyFront (hN : 2 ≤ N) (ψ : Field N) {v : Field N}
    (hv : Continuous v) (hs : Closures v)
    (hl : regularBoundary {x | v x < 0}) (hr : regularBoundary {x | v x ≤ 0}) :
    WholeGeometry ψ v := by
  obtain ⟨hlf, hrf⟩ := frontiersOfClosures hv hs
  have hz : volume {x | v x = 0} = 0 := by
    rw [hlf, volumeFrontierZero hN hl]
  have he := phasesAgree v hz
  refine ⟨hlf, hrf, hl, hr, ?_, ?_, ?_, hz, he, ?_, anisoPerimeterCongr he ψ⟩
  · rw [hlf]
    exact hl.2.2.1
  · rw [hlf]
    exact hl.2.2.2
  · rw [hrf]
    exact hr.2.2.2
  · intro U
    exact perimeter_congr_ae (ae_restrict_of_ae he)

theorem transferFront {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ψ : Field N} (hN : 2 ≤ N) (hψ : NormData ψ)
    {k : ℝ} (hk : 0 < k) {V : Ω → Field N}
    (hc : ∀ ω, Continuous (V ω)) (hm : ∀ x, Measurable (fun ω => V ω x))
    (hs : ∀ᵐ ω ∂μ, Closures (V ω))
    (hreg : ∀ᵐ ω ∂μ, regularBoundary {x | V ω x < 0} ∧ regularBoundary {x | V ω x ≤ 0})
    (htube : tubeBounds μ (polar ψ) k (fun ω => {y | V ω y < 0})) :
    FrontAt μ ψ k V := by
  have hgeo : ∀ᵐ ω ∂μ, WholeGeometry ψ (V ω) := by
    filter_upwards [hs, hreg] with ω hsω hrω
    exact identifyFront hN ψ (hc ω) hsω hrω.1 hrω.2
  have he : ∀ᵐ ω ∂μ, {y | V ω y = 0} = frontier {y | V ω y < 0} :=
    hgeo.mono fun _ h => h.1
  have ht := wholeFrontTube hψ.polar_norm V hc hm he htube
  refine ⟨hgeo, ?_, ht⟩
  funext x
  have hb := (ht x 0 le_rfl).2
  have hbound : 2 * cdf (gaussianReal 0 1) (0 / k) - 1 = 0 := by
    rw [show 0 / k = 0 from (div_eq_iff hk.ne').mpr (zero_mul k).symm,
      Probability.cdf_gaussianReal_self 0 one_ne_zero]
    norm_num
  rw [hbound] at hb
  have hz := (measureReal_eq_zero_iff (measure_lt_top μ _).ne).mp
    (le_antisymm hb measureReal_nonneg)
  apply measureReal_congr
  apply phasesAgree (fun ω => V ω x)
  refine measure_mono_null ?_ hz
  intro ω hω
  have hd := ed_le_of_mem (polar ψ) x (show x ∈ {y | V ω y = 0} from hω)
  rwa [(hψ.polar_norm.2.1 _).mpr (sub_self x)] at hd

end BCF
end
end

/- BcfFront.Integrable -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem profileTail {p b : ℝ} (hp : 0 < p ∧ p < 1)
    (ht : p ≤ cdf (gaussianReal 0 1) b) (hb : b ≤ 0) :
    p ≤ 1 / 2 ∧ Probability.gaussianIsoperimetricProfile p ≤ gaussianPDFReal 0 1 b := by
  have hp' : p ∈ Ioo (0 : ℝ) 1 := hp
  have hq : (gaussianReal 0 1).quantile p ≤ b := by
    apply (Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.mp
    rw [Probability.cdf_quantile_gaussianReal 0 one_ne_zero hp']
    exact ht
  constructor
  · exact (ht.trans (monotone_cdf _ hb)).trans_eq (Probability.cdf_gaussianReal_self 0 one_ne_zero)
  · rw [Probability.gaussianIsoperimetricProfile_of_mem_Ioo hp']
    apply Probability.gaussianPDFReal_le_of_sq_le
    rw [sub_zero, sub_zero, sq_le_sq, abs_of_nonpos hb, abs_of_nonpos (hq.trans hb)]
    exact neg_le_neg hq

theorem integrableOccupationProfile {σ p : Field N} {C D : ℝ} (hσ : NormData σ)
    (hD : 0 < D) (hm : Measurable p) (hp : ∀ x, 0 < p x ∧ p x < 1)
    (ht : ∀ x, p x ≤ cdf (gaussianReal 0 1) ((C - σ x) / D)) :
    Integrable (fun x => Probability.gaussianIsoperimetricProfile (p x)) volume := by
  obtain ⟨c, _, hc, _, hbound⟩ := hσ.equiv
  let b := c^2 / (4 * D^2)
  have hb : 0 < b := by unfold b; positivity
  have hg : Integrable (fun x : X N => Real.exp (-b * ‖x‖^2)) volume := by
    apply Integrable.of_integral_ne_zero
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
    exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'
  let A := (Real.sqrt (2 * Real.pi))⁻¹
  let H := C^2 / (2 * D^2)
  refine (hg.const_mul (A * Real.exp H)).mono_nonneg
    (Probability.continuous_gaussianIsoperimetricProfile.measurable.comp hm).aestronglyMeasurable
    (Eventually.of_forall fun x => Probability.gaussianIsoperimetricProfile_nonneg (p x))
    (Eventually.of_forall fun x => ?_)
  let Q := (gaussianReal 0 1).quantile (p x)
  have hx : p x ∈ Ioo (0 : ℝ) 1 := hp x
  have hQ : Q ≤ (C - σ x) / D := by
    apply (Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.mp
    unfold Q
    rw [Probability.cdf_quantile_gaussianReal 0 one_ne_zero hx]
    exact ht x
  have hle : c * ‖x‖ ≤ C - D * Q := by
    linarith only [(hbound x).1, (le_div_iff₀' hD).mp hQ]
  have hsq := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg x)) hle 2
  have he : -Q^2 / 2 ≤ H + -b * ‖x‖^2 := by
    unfold H b
    field_simp
    linarith only [hsq, sq_nonneg (C + D * Q)]
  rw [Probability.gaussianIsoperimetricProfile_of_mem_Ioo hx]
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (inv_nonneg.mpr (Real.sqrt_nonneg _))

end BCF
end
end

/- BcfFront.Total -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem finiteExpectedPerimeter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ψ : Field N} {k : ℝ} {F : Ω → Set (X N)} (hb : perimeterBounds μ ψ k F)
    (hm : Measurable (occupation μ F))
    (hp : ∀ x, 0 < occupation μ F x ∧ occupation μ F x < 1)
    (hi : Integrable (fun x => Probability.gaussianIsoperimetricProfile (occupation μ F x))
      volume) :
    TotalEstimate μ ψ k F := by
  obtain ⟨hmeas, hle, _⟩ := hb univ isOpen_univ
  rw [setLIntegral_univ] at hle
  have hfinite := (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (Eventually.of_forall fun x =>
      Probability.gaussianIsoperimetricProfile_nonneg (occupation μ F x))).mpr hi
  have hbound := lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := k⁻¹)) hfinite)
  have he := hle.trans_lt hbound
  exact ⟨hm, hp, hi, hmeas, hle, hbound, he, ae_lt_top' hmeas he.ne⟩

theorem totalFromTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ψ : Field N} {k C D : ℝ} {F : Ω → Set (X N)}
    (hψ : NormData ψ) (hD : 0 < D) (hb : perimeterBounds μ ψ k F)
    (hm : Measurable (occupation μ F)) (hp : ∀ x, 0 < occupation μ F x)
    (ht : ∀ x, occupation μ F x ≤ cdf (gaussianReal 0 1) ((C - polar ψ x) / D)) :
    GaussianTail (polar ψ) (occupation μ F) C D ∧ TotalEstimate μ ψ k F := by
  have hp' (x : X N) : 0 < occupation μ F x ∧ occupation μ F x < 1 :=
    ⟨hp x, (ht x).trans_lt (Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _)⟩
  constructor
  · intro x
    refine ⟨ht x, fun hx => profileTail (hp' x) (ht x) ?_⟩
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hD.le
  · exact finiteExpectedPerimeter hb hm hp'
      (integrableOccupationProfile hψ.polar_norm hD hm hp' ht)

end BCF
end
end

/- BcfFront.Occupation -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem positiveOccupation (ν : Measure PathSpace) [IsProbabilityMeasure ν]
    {q : PathSpace → X N → EReal} (hd : ∀ z, DecayingCut (q z))
    (hm : Measurable (fun u : PathSpace × X N => q u.1 u.2))
    {p : Field N} (hp : ∀ x, p x = ∫ z, gaussCDF (q z x) ∂ν) :
    Measurable p ∧ ∀ x, 0 < p x := by
  have hu := measurableGaussCDF.comp hm
  constructor
  · rw [show p = fun x => ∫ z, gaussCDF (q z x) ∂ν from funext hp]
    exact hu.stronglyMeasurable.integral_prod_left'.measurable
  intro x
  rw [hp x]
  let g (z : PathSpace) := gaussCDF (q z x)
  have hg : Measurable g := hu.comp (measurable_id.prodMk measurable_const)
  have hg0 (z) : 0 < g z := by
    obtain ⟨r, hr, _⟩ := hd z
    unfold g
    rw [hr x, gaussCDF_coe]
    exact Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have hi : Integrable g ν := by
    refine Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hg0 z)]
    exact (gaussCDF_mem _).2
  have hs : Function.support g = univ :=
    Set.eq_univ_of_forall fun z => (hg0 z).ne'
  apply (integral_pos_iff_support_of_nonneg (fun z => (hg0 z).le) hi).mpr
  rw [hs, measure_univ]
  exact zero_lt_one

theorem occupationTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Ω → PathSpace} (hw : HasLaw W wienerMeasure μ)
    {t : ℝ≥0} (ht : 0 < t) {β C : ℝ} (hβ : 0 < β) {σ : Field N}
    {F : Ω → Set (X N)} (hout : ∀ ω x, x ∈ F ω → σ x - C + β * W ω t ≤ 0) :
    ∀ x, occupation μ F x ≤ cdf (gaussianReal 0 1) ((C - σ x) / (β * Real.sqrt t)) := by
  intro x
  have hsub : {ω | x ∈ F ω} ⊆ {ω | W ω t ∈ Iic ((C - σ x) / β)} := by
    intro ω hω
    apply (le_div_iff₀' hβ).mpr
    linarith [hout ω x hω]
  refine (measureReal_mono hsub).trans_eq ?_
  have h : HasLaw (fun ω => W ω t) (gaussianReal 0 t) μ :=
    (hasLaw_eval_wienerMeasure t).comp hw
  rw [h.measureReal_eq (p := fun a => a ∈ Iic ((C - σ x) / β)) measurableSet_Iic]
  change (gaussianReal 0 t).real (Iic _) = _
  rw [← cdf_eq_real, Probability.cdf_gaussianReal_eq_cdf_zero_one 0 ht.ne',
    sub_zero, div_div]

end BCF
end
end

/- BcfFront.Bounded -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem boundedWhole {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ ψ : Field N} {g : Force N} {E : Set (X N)}
    {J : Solver N} {S : FlowMap N} {W : Ω → PathSpace}
    (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ)
    (hg : LocalForce (polar ψ) g) (he : Initial (polar ψ) E)
    (hl : ∀ w : PathSpace, GoodPath w → HasLimit (polar ψ) J g (sd (polar ψ) E) w (S w))
    (hw : HasLaw W wienerMeasure μ) (h0 : ∀ ω, W ω 0 = 0)
    {β M G : ℝ} {t : ℝ≥0} (hβ : 0 < β) (ht : 0 < t)
    (hb : ∀ᵐ s ∂(volume.restrict (Icc 0 (t : ℝ))), Bounds (polar ψ) g G M s)
    (hbd : Bornology.IsBounded E)
    (hlevel : CommonLevel μ (polar ψ) (β * cWeight M t) E (fun ω x => S (β • W ω) (x,t)))
    (hfront : FrontAt μ ψ (β * cWeight M t) (fun ω x => S (β • W ω) (x,t)))
    (hper : ∀ F : Ω → Set (X N),
      (F = (fun ω => {x | S (β • W ω) (x,t) < 0}) ∨
       F = (fun ω => {x | S (β • W ω) (x,t) ≤ 0})) →
      perimeterBounds μ ψ (β * cWeight M t) F) :
    ∃ R : ℝ, (∀ x ∈ E, polar ψ x ≤ R) ∧
      ∀ F : Ω → Set (X N),
        (F = (fun ω => {x | S (β • W ω) (x,t) < 0}) ∨
         F = (fun ω => {x | S (β • W ω) (x,t) ≤ 0})) →
        GaussianTail (polar ψ) (occupation μ F) (R + G * (t : ℝ)) (β * Real.sqrt t) ∧
        TotalEstimate μ ψ (β * cWeight M t) F := by
  have hcl : IsClosed E := he.2.1.symm ▸ isClosed_closure
  have hK := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hcl,hbd⟩
  obtain ⟨R,hr⟩ := hK.bddAbove_image hψ.polar_norm.continuous.continuousOn
  have hR : ∀ x ∈ E, polar ψ x ≤ R := fun x hx => hr ⟨x,hx,rfl⟩
  obtain ⟨ν,_,_,q,hν,_,hm,_,hd,_,hocc⟩ := hlevel
  obtain ⟨hpm,hpos⟩ := positiveOccupation ν (hd hbd) hm hocc
  refine ⟨R,hR,?_⟩
  intro F hF
  have hpeq : occupation μ F = occupation μ (fun ω => {x | S (β • W ω) (x,t) < 0}) := by
    rcases hF with rfl | rfl
    · rfl
    · exact hfront.2.1.symm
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
  exact totalFromTail hψ hD (hper F hF) (hpeq.symm ▸ hpm) (hpeq.symm ▸ hpos)
    (occupationTail hw ht hβ hout)

end BCF
end
end

/- BcfFront.Theorem13 -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF
variable {N : ℕ}

theorem theorem13 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
        HasLimit (polar ψ) J g (sd (polar ψ) E) w (S w)) ∧
      ∀ (β M G : ℝ) (t : ℝ≥0), 0 < β → 0 < t → 0 ≤ M →
      (∀ᵐ s ∂(volume.restrict (Icc 0 (t : ℝ))), Bounds (polar ψ) g G M s) →
      FrontAt μ ψ (β * cWeight M t) (fun ω x => S (β • W ω) (x,t)) ∧
      CommonLevel μ (polar ψ) (β * cWeight M t) E (fun ω x => S (β • W ω) (x,t)) ∧
      (Bornology.IsBounded E →
        ∃ R : ℝ, (∀ x ∈ E, polar ψ x ≤ R) ∧
        ∀ F : Ω → Set (X N),
          (F = (fun ω => {x | S (β • W ω) (x,t) < 0}) ∨
           F = (fun ω => {x | S (β • W ω) (x,t) ≤ 0})) →
          GaussianTail (polar ψ) (occupation μ F) (R + G * (t : ℝ)) (β * Real.sqrt t) ∧
          TotalEstimate μ ψ (β * cWeight M t) F) := by
  have hf : UniformContinuous (sd (polar ψ) E) := by
    obtain ⟨_,h⟩ := sd_lip hψ.polar_norm he.1
    exact h.uniformContinuous
  obtain ⟨W,hm,hw,h0,hi,hex,hsol⟩ := theorem12Family hB hN hφ hψ h₁ h₂ hcv hg hf
  refine ⟨W,hm,hw,h0,hi,hex,?_⟩
  intro J hj
  obtain ⟨S,hs,hl,hphase⟩ := hsol J hj
  refine ⟨S,hs,hl,?_⟩
  intro β M G t hβ ht hM hb
  obtain ⟨hreg,hest⟩ := hphase β M G t hβ ht hM hb
  have hk := mul_pos hβ (cWeight_pos M ht)
  let V (ω : Ω) (x : X N) := S (β • W ω) (x,t)
  have hc (ω : Ω) : Continuous (V ω) :=
    (S (β • W ω)).continuous.comp (continuous_id.prodMk continuous_const)
  have hx (x : X N) : Measurable (fun ω => V ω x) := by
    have hu : Continuous (fun w : PathSpace => S (β • w) (x,t)) :=
      (continuous_eval_const (x,t)).comp (hs.comp (show Continuous (fun w : PathSpace => β • w) by fun_prop))
    exact hu.measurable.comp hm.measurable
  have hslice := sharedSlice hN hφ hψ hj h₂ hcv hg he hl hB hi h₁ hβ ht
  have htube := (hest _ (Or.inl rfl)).2.1
  have hfront := transferFront hN hψ hk hc hx hslice hreg htube
  have hlevel := commonLevelAt hN hφ hψ hj h₂ hcv hg he hl hw h0 hβ ht hM hb
  refine ⟨hfront,hlevel,?_⟩
  intro hbd
  exact boundedWhole hN hφ hψ hj h₂ hg he hl hw h0 hβ ht hb hbd hlevel hfront
    (fun F hF => (hest F hF).1)

end BCF
end
end
