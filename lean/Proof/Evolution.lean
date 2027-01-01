module

public import Proof.Definitions
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import TauCeti.Analysis.Calculus.EulerHomogeneous
public import TauCeti.Analysis.Calculus.FDeriv.Smul
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Convex.Cone.Extension
public import TauCeti.Analysis.Convex.Differentiability
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Probability.BrownianMotion.Vector.Basic
public import TauCeti.Probability.BrownianMotion.Version
public import TauCeti.Probability.Distributions.Gaussian.Support
public import TauCeti.Probability.Independence.CondExp
public import TauCeti.Topology.Frontier
public import TauCeti.Topology.Sets.OuterInnerLimit
public import TauCeti.Topology.UniformSpace.UniformConvergence.Complete

@[expose] public section

/- BrownianCrystallineFlow.Probability.Paths -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ}

theorem wienerTransfer (hB : IsBrownianReal B μ) :
    ∃ W : Ω → C(ℝ≥0, ℝ), StronglyMeasurable W ∧
      (∀ ξ, W ξ 0 = 0) ∧ IsBrownianReal (fun t ξ => W ξ t) μ ∧
      (∀ᵐ ξ ∂μ, ∀ t, W ξ t = B t ξ) ∧
      IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) (μ.map W) := by
  obtain ⟨X, hXm, hXc, hX0, hX, hXB⟩ :=
    hB.exists_stronglyMeasurable_continuous_indist
  let W : Ω → C(ℝ≥0, ℝ) := fun ξ => ⟨fun t => X t ξ, hXc ξ⟩
  have hW : Measurable W :=
    ContinuousMap.measurable_iff_eval.mpr fun t => (hXm t).measurable
  refine ⟨W, hW.stronglyMeasurable, hX0, hX, hXB, ?_⟩
  refine { hasLaw := fun I => ?_, cont := ?_ }
  · have hI : Measurable (fun w : C(ℝ≥0, ℝ) => I.restrict (w : ℝ≥0 → ℝ)) :=
      Measurable.of_eval fun i => ContinuousMap.measurable_eval i.val
    exact ⟨hI.aemeasurable, (Measure.map_map hI hW).trans (hX.hasLaw I).map_eq⟩
  · have hcont : {w : C(ℝ≥0, ℝ) | Continuous w} = univ :=
      Set.eq_univ_of_forall fun w => w.continuous
    change {w : C(ℝ≥0, ℝ) | Continuous w} ∈ ae (μ.map W)
    rw [hcont, mem_ae_iff_prob_eq_one MeasurableSet.univ, measure_univ]

theorem scaledBrownianVersion (hB : IsBrownianReal B μ) (β : ℝ) :
    ∃ V : Ω → C(ℝ≥0, ℝ), StronglyMeasurable V ∧
      (∀ ξ, GoodPath (V ξ)) ∧
      ∃ A : Set Ω, MeasurableSet A ∧ μ A = 1 ∧ ∀ ξ ∈ A, ∀ t, V ξ t = β * B t ξ := by
  obtain ⟨W, hWm, hW0, -, hWB, -⟩ := wienerTransfer hB
  refine ⟨β • W, hWm.const_smul β, fun ξ => ⟨(β • W ξ).continuous, ?_⟩, ?_⟩
  · change β * W ξ 0 = 0
    rw [hW0, mul_zero]
  obtain ⟨S, hsub, hS, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hWB)
  refine ⟨Sᶜ, hS.compl, (prob_compl_eq_one_iff hS).mpr hnull, fun ξ hξ t => ?_⟩
  have h : ∀ s, W ξ s = B s ξ := Classical.byContradiction fun hn => hξ (hsub hn)
  exact congrArg (β * ·) (h t)

end BCF
end
end

/- BrownianCrystallineFlow.Geometry -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

private theorem NormData.pos_of_ne {a : Field N} (ha : NormData a) {x : X N} (hx : x ≠ 0) :
    0 < a x :=
  lt_of_le_of_ne (ha.1 x) (Ne.symm (mt (ha.2.1 x).mp hx))

theorem NormData.continuous {a : Field N} (ha : NormData a) : Continuous a := by
  refine continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ ⟨convex_univ, ?_⟩)
  intro x _ y _ s t hs ht _
  simpa only [ha.2.2.1, abs_of_nonneg hs, abs_of_nonneg ht, smul_eq_mul] using
    ha.2.2.2 (s • x) (t • y)

theorem NormData.equiv {a : Field N} (ha : NormData a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x, c * ‖x‖ ≤ a x ∧ a x ≤ C * ‖x‖ := by
  -- Both bounds on the sphere also hold when the sphere is empty.
  have hK := isCompact_sphere (0 : X N) 1
  have hpos : ∀ x ∈ Metric.sphere (0 : X N) 1, 0 < a x := by
    intro x hx
    apply ha.pos_of_ne
    exact ne_zero_of_norm_ne_zero (by rw [mem_sphere_zero_iff_norm.mp hx]; exact one_ne_zero)
  obtain ⟨c, hc, hlow⟩ := hK.exists_forall_le' ha.continuous.continuousOn hpos
  obtain ⟨C, hhigh⟩ := (hK.image ha.continuous).bddAbove
  refine ⟨c, max C 1, hc, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x
  by_cases hx : x = 0
  · subst x
    simp [(ha.2.1 0).mpr rfl]
  have hn := norm_pos_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : X N) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hx)
  have hl := hlow _ hu
  have hr := hhigh (mem_image_of_mem a hu)
  rw [ha.2.2.1, abs_of_pos (inv_pos.mpr hn)] at hl hr
  exact ⟨(le_inv_mul_iff₀' hn).mp hl, (inv_mul_le_iff₀' hn).mp (hr.trans (le_max_left _ _))⟩

theorem NormData.compactBall {a : Field N} (ha : NormData a) (r : ℝ) :
    IsCompact {x | a x ≤ r} := by
  obtain ⟨c, _, hc, _, h⟩ := ha.equiv
  refine (isCompact_closedBall (0 : X N) (r / c)).of_isClosed_subset
    (isClosed_le ha.continuous continuous_const) ?_
  intro x hx
  exact mem_closedBall_zero_iff.mpr ((le_div_iff₀' hc).mpr ((h x).1.trans hx))

private theorem NormData.polar_max {a : Field N} (ha : NormData a) (y : X N) :
    IsGreatest {r | ∃ p, a p ≤ 1 ∧ r = ⟪p, y⟫_ℝ} (polar a y) := by
  have hi : Continuous (fun p : X N ↦ ⟪p, y⟫_ℝ) := continuous_id.inner continuous_const
  have hs : {r | ∃ p, a p ≤ 1 ∧ r = ⟪p, y⟫_ℝ} = (fun p ↦ ⟪p, y⟫_ℝ) '' {p | a p ≤ 1} := by
    ext r
    exact exists_congr fun p ↦ and_congr Iff.rfl eq_comm
  unfold polar
  rw [hs]
  exact ((ha.compactBall 1).image hi).isGreatest_sSup
    ⟨_, 0, ((ha.2.1 0).mpr rfl).trans_le zero_le_one, rfl⟩

private theorem NormData.abs_inner_le_polar {a : Field N} (ha : NormData a)
    {x : X N} (hx : a x ≤ 1) (y : X N) : |⟪x, y⟫_ℝ| ≤ polar a y := by
  have hn : a (-x) = a x := by simpa using ha.2.2.1 (-1) x
  refine abs_le'.mpr ⟨(ha.polar_max y).2 ⟨x, hx, rfl⟩, ?_⟩
  exact (ha.polar_max y).2 ⟨-x, hn.trans_le hx, (inner_neg_left x y).symm⟩

private theorem NormData.abs_inner_le {a : Field N} (ha : NormData a) (x y : X N) :
    |⟪x, y⟫_ℝ| ≤ a x * polar a y := by
  by_cases hx : x = 0
  · subst x
    simp [(ha.2.1 0).mpr rfl]
  have h := ha.pos_of_ne hx
  have hu : a ((a x)⁻¹ • x) ≤ 1 := by
    rw [ha.2.2.1, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  have hb := ha.abs_inner_le_polar hu y
  rwa [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr h), inv_mul_le_iff₀ h] at hb

theorem NormData.polar_norm {a : Field N} (ha : NormData a) :
    NormData (polar a) := by
  have hnn : ∀ y, 0 ≤ polar a y := by
    intro y
    have h₀ : a 0 ≤ 1 := ((ha.2.1 0).mpr rfl).trans_le zero_le_one
    exact (abs_nonneg _).trans (ha.abs_inner_le_polar h₀ y)
  refine ⟨hnn, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have h := ha.abs_inner_le x x
      rw [hx, mul_zero] at h
      exact real_inner_self_nonpos.mp (le_of_abs_le h)
    · rintro rfl
      obtain ⟨p, _, hp⟩ := (ha.polar_max 0).1
      exact hp.trans (inner_zero_right p)
  · intro r x
    apply le_antisymm
    · obtain ⟨p, hp, he⟩ := (ha.polar_max (r • x)).1
      rw [he, real_inner_smul_right]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (ha.abs_inner_le_polar hp x) (abs_nonneg _)
    · obtain ⟨p, hp, he⟩ := (ha.polar_max x).1
      have h := ha.abs_inner_le_polar hp (r • x)
      rwa [real_inner_smul_right, abs_mul, ← he, abs_of_nonneg (hnn x)] at h
  · intro x y
    obtain ⟨p, hp, he⟩ := (ha.polar_max (x + y)).1
    rw [he, inner_add_right]
    exact add_le_add (le_of_abs_le (ha.abs_inner_le_polar hp x))
      (le_of_abs_le (ha.abs_inner_le_polar hp y))

theorem NormData.inner_le {a : Field N} (ha : NormData a) (x y : X N) :
    ⟪x, y⟫_ℝ ≤ a x * polar a y := by
  exact le_of_abs_le (ha.abs_inner_le x y)

theorem polarComparison {φ ψ : Field N} (hφ : NormData φ) (hψ : NormData ψ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x, c * polar φ x ≤ polar ψ x ∧
      polar ψ x ≤ C * polar φ x := by
  obtain ⟨cφ, Cφ, hcφ, hCφ, h₁⟩ := hφ.polar_norm.equiv
  obtain ⟨cψ, Cψ, hcψ, hCψ, h₂⟩ := hψ.polar_norm.equiv
  refine ⟨cψ / Cφ, Cψ / cφ, div_pos hcψ hCφ, div_pos hCψ hcφ, fun x ↦ ⟨?_, ?_⟩⟩
  · calc
      _ ≤ cψ / Cφ * (Cφ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (h₁ x).2 (div_pos hcψ hCφ).le
      _ = cψ * ‖x‖ := by rw [← mul_assoc, div_mul_cancel₀ _ hCφ.ne']
      _ ≤ _ := (h₂ x).1
  · calc
      _ ≤ Cψ * ‖x‖ := (h₂ x).2
      _ = Cψ / cφ * (cφ * ‖x‖) := by rw [← mul_assoc, div_mul_cancel₀ _ hcφ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (h₁ x).1 (div_pos hCψ hcφ).le

end BCF
end
end

/- BrownianCrystallineFlow.Duality -/
section
open Filter Set
open scoped Topology InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

private theorem NormData.polar_le_of_inner_le {a : Field N} (ha : NormData a)
    {v : X N} {r : ℝ} (h : ∀ p, a p ≤ 1 → ⟪p, v⟫_ℝ ≤ r) : polar a v ≤ r := by
  unfold polar
  refine csSup_le ⟨_, 0, ((ha.2.1 0).mpr rfl).trans_le zero_le_one, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact h p hp

theorem NormData.bipolar_eq {a : Field N} (ha : NormData a) :
    polar (polar a) = a := by
  funext x
  apply le_antisymm
  · apply ha.polar_norm.polar_le_of_inner_le
    intro p hp
    rw [real_inner_comm]
    exact (ha.inner_le x p).trans (mul_le_of_le_one_right (ha.1 x) hp)
  · -- Take a supporting functional at x and represent it by a Euclidean vector.
    have h₀ : a 0 < 1 := ((ha.2.1 0).mpr rfl).trans_lt zero_lt_one
    have hnear : ∀ᶠ q in 𝓝 (0 : X N), a q ≤ 1 :=
      (ha.continuous.tendsto 0).eventually (eventually_le_nhds h₀)
    obtain ⟨ℓ, hℓ, hℓx⟩ := TauCeti.exists_continuousLinearMap_le_sublinear_apply_eq a
      (fun c hc q ↦ by rw [ha.2.2.1, abs_of_pos hc]) ha.2.2.2 hnear x
    let p := (InnerProductSpace.toDual ℝ (X N)).symm ℓ
    have hrepr (q : X N) : ⟪p, q⟫_ℝ = ℓ q := InnerProductSpace.toDual_symm_apply
    have hp : polar a p ≤ 1 := by
      apply ha.polar_le_of_inner_le
      intro q hq
      rw [real_inner_comm, hrepr]
      exact (hℓ q).trans hq
    calc
      a x = ⟪p, x⟫_ℝ := ((hrepr x).trans hℓx).symm
      _ ≤ polar a p * polar (polar a) x := ha.polar_norm.inner_le p x
      _ ≤ _ := mul_le_of_le_one_left (ha.polar_norm.polar_norm.1 x) hp

theorem NormData.convexWulff {a : Field N} (ha : NormData a) (x : X N) (R : ℝ) :
    Convex ℝ {y | polar a (y - x) ≤ R} := by
  have h : Convex ℝ {y | polar a y ≤ R} := by
    refine Convex_subadditive_le ha.polar_norm.2.2.2 ?_ R
    intro c y hc
    rw [ha.polar_norm.2.2.1, abs_of_nonneg hc]
  simp only [sub_eq_add_neg]
  exact h.translate_preimage_left (-x)

theorem NormData.compactWulff {a : Field N} (ha : NormData a) (x : X N) (R : ℝ) :
    IsCompact {y | polar a (y - x) ≤ R} := by
  simp only [sub_eq_add_neg]
  exact (Homeomorph.addRight (-x)).isCompact_preimage.mpr (ha.polar_norm.compactBall R)

theorem polarGeometry {φ ψ : Field N} (hφ : NormData φ) (hψ : NormData ψ) :
    NormData (polar φ) ∧ NormData (polar ψ) ∧
    polar (polar φ) = φ ∧ polar (polar ψ) = ψ ∧
    (∀ x y : X N, ⟪x, y⟫_ℝ ≤ φ x * polar φ y ∧ ⟪x, y⟫_ℝ ≤ ψ x * polar ψ y) ∧
    (∀ (x : X N) (R : ℝ), Convex ℝ {y | polar φ (y - x) ≤ R} ∧
      IsCompact {y | polar φ (y - x) ≤ R}) ∧
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧ ∀ x, c₀ * polar φ x ≤ polar ψ x ∧
      polar ψ x ≤ C₀ * polar φ x := by
  obtain ⟨c, C, hc, _, h⟩ := polarComparison hφ hψ
  refine ⟨hφ.polar_norm, hψ.polar_norm, hφ.bipolar_eq, hψ.bipolar_eq,
    fun x y ↦ ⟨hφ.inner_le x y, hψ.inner_le x y⟩,
    fun x R ↦ ⟨hφ.convexWulff x R, hφ.compactWulff x R⟩,
    c, max c C, hc, le_max_left _ _, fun x ↦ ⟨(h x).1, ?_⟩⟩
  exact (h x).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hφ.polar_norm.1 x))

end BCF
end
end

/- BrownianCrystallineFlow.Slices -/
section
open Filter Set TopologicalSpace
open scoped NNReal Topology

namespace BCF

variable {N : ℕ}

def SignPersistence (U : Y N → ℝ) : Prop :=
  ∀ s : ℝ≥0, 0 < s → ∀ x : X N, U (x, s) = 0 → ∀ O ∈ 𝓝 x,
    ((∀ y ∈ O, 0 ≤ U (y, s)) →
      ∃ V ∈ 𝓝 x, ∃ a : ℝ≥0, 0 < a ∧ ∀ y ∈ V, ∀ t ∈ Ioo s (s + a), 0 ≤ U (y, t)) ∧
    ((∀ y ∈ O, U (y, s) ≤ 0) →
      ∃ V ∈ 𝓝 x, ∃ a : ℝ≥0, 0 < a ∧ ∀ y ∈ V, ∀ t ∈ Ioo s (s + a), U (y, t) ≤ 0)

theorem finiteSliceTimes (U : Y N → ℝ) (hc : Closures U)
    {V : Set (X N)} (hV : IsOpen V) {T a : ℝ≥0} (ha : 0 < a)
    {S : Set ℝ≥0} (hS : S ⊆ Ioc 0 T)
    (hz : ∀ s ∈ S, ∃ x ∈ V, U (x, s) = 0)
    (hp : ∀ s ∈ S, (∀ y ∈ V, ∀ t ∈ Ioo s (s + a), 0 ≤ U (y, t)) ∨
      (∀ y ∈ V, ∀ t ∈ Ioo s (s + a), U (y, t) ≤ 0)) :
    S.Finite ∧ (S.ncard : ℝ≥0) ≤ 1 + T / a := by
  have hgap {s t : ℝ≥0} (hs : s ∈ S) (ht : t ∈ S) (hst : s < t) : s + a ≤ t := by
    apply le_of_not_gt
    intro ht'
    obtain ⟨x, hx, hx0⟩ := hz t ht
    have hxt : (x, t) ∈ V ×ˢ Ioo s (s + a) := ⟨hx, hst, ht'⟩
    rcases hp s hs with hpos | hneg
    · have hcl : (x, t) ∈ closure {p | U p < 0} := by rw [hc.1]; exact hx0.le
      obtain ⟨⟨y, u⟩, ⟨hy, hu⟩, hlt⟩ :=
        mem_closure_iff.mp hcl _ (hV.prod isOpen_Ioo) hxt
      exact (hpos y hy u hu).not_gt hlt
    · have hcl : (x, t) ∈ closure {p | 0 < U p} := by rw [hc.2]; exact hx0.ge
      obtain ⟨⟨y, u⟩, ⟨hy, hu⟩, hlt⟩ :=
        mem_closure_iff.mp hcl _ (hV.prod isOpen_Ioo) hxt
      exact (hneg y hy u hu).not_gt hlt
  let f : ℝ≥0 → ℕ := fun s => ⌊s / a⌋₊
  have hf : StrictMonoOn f S := by
    intro s hs t ht hst
    have h := Nat.floor_mono (div_le_div_of_nonneg_right (hgap hs ht hst) ha.le)
    rw [add_div, div_self ha.ne', Nat.floor_add_one zero_le] at h
    exact Nat.succ_le_iff.mp h
  let B := Finset.range (⌊T / a⌋₊ + 1)
  have hmap : MapsTo f S (B : Set ℕ) := by
    intro s hs
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (hS hs).2 ha.le)))
  refine ⟨B.finite_toSet.of_injOn hmap hf.injOn, ?_⟩
  have hcard := Set.ncard_le_ncard_of_injOn f (fun _ hs => hmap hs) hf.injOn B.finite_toSet
  rw [ncard_coe_finset, show B.card = ⌊T / a⌋₊ + 1 from Finset.card_range _] at hcard
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_add, Nat.cast_one, add_comm]
  exact add_le_add_right (Nat.floor_le zero_le) _

private theorem bad_slice_witness (U : Y N → ℝ) (hu : Continuous U)
    (s : ℝ≥0) (hs : ¬ Slice U s) :
    ∃ x : X N, U (x, s) = 0 ∧ ∃ O ∈ 𝓝 x,
      (∀ y ∈ O, 0 ≤ U (y, s)) ∨ (∀ y ∈ O, U (y, s) ≤ 0) := by
  by_contra h
  apply hs
  have hcont : Continuous fun x => U (x, s) := hu.comp (continuous_id.prodMk continuous_const)
  constructor
  · refine Subset.antisymm (closure_minimal (fun y hy => (show U (y, s) < 0 from hy).le)
      (isClosed_le hcont continuous_const)) ?_
    intro x hx
    rcases (show U (x, s) ≤ 0 from hx).eq_or_lt with he | hlt
    · apply mem_closure_iff.mpr
      intro O hO hxO
      by_contra hnone
      exact h ⟨x, he, O, hO.mem_nhds hxO, Or.inl fun y hy =>
        le_of_not_gt fun hneg => hnone ⟨y, hy, hneg⟩⟩
    · exact subset_closure hlt
  · refine Subset.antisymm (closure_minimal (fun y hy => (show 0 < U (y, s) from hy).le)
      (isClosed_le continuous_const hcont)) ?_
    intro x hx
    rcases (show 0 ≤ U (x, s) from hx).eq_or_lt with he | hlt
    · apply mem_closure_iff.mpr
      intro O hO hxO
      by_contra hnone
      exact h ⟨x, he.symm, O, hO.mem_nhds hxO, Or.inr fun y hy =>
        le_of_not_gt fun hpos => hnone ⟨y, hy, hpos⟩⟩
    · exact subset_closure hlt

theorem countableBadSlices (U : Y N → ℝ) (hu : Continuous U) (hc : Closures U)
    (hp : SignPersistence U) : CountableFailures U := by
  let a (n : ℕ) := 1 / ((n : ℝ≥0) + 1)
  let S (V : countableBasis (X N)) (T n : ℕ) : Set ℝ≥0 :=
    {s | s ∈ Ioc 0 (T : ℝ≥0) ∧ (∃ x ∈ V.val, U (x, s) = 0) ∧
      ((∀ y ∈ V.val, ∀ t ∈ Ioo s (s + a n), 0 ≤ U (y, t)) ∨
       (∀ y ∈ V.val, ∀ t ∈ Ioo s (s + a n), U (y, t) ≤ 0))}
  have hfin (V : countableBasis (X N)) (T n : ℕ) : (S V T n).Finite :=
    (finiteSliceTimes U hc ((isBasis_countableBasis _).isOpen V.property)
      (T := T) (a := a n) Nat.one_div_pos_of_nat (S := S V T n)
      (fun _ hs => hs.1) (fun _ hs => hs.2.1) (fun _ hs => hs.2.2)).1
  refine (countable_iUnion fun V => countable_iUnion fun T =>
    countable_iUnion fun n => (hfin V T n).countable).mono ?_
  rintro s ⟨hs, hbad⟩
  obtain ⟨x, hx, O, hO, hsign⟩ := bad_slice_witness U hu s hbad
  obtain ⟨V, hV, b, hb, hpres⟩ :
      ∃ V ∈ 𝓝 x, ∃ b : ℝ≥0, 0 < b ∧
        ((∀ y ∈ V, ∀ t ∈ Ioo s (s + b), 0 ≤ U (y, t)) ∨
         (∀ y ∈ V, ∀ t ∈ Ioo s (s + b), U (y, t) ≤ 0)) := by
    rcases hsign with hpos | hneg
    · obtain ⟨V, hV, b, hb, h⟩ := (hp s hs x hx O hO).1 hpos
      exact ⟨V, hV, b, hb, Or.inl h⟩
    · obtain ⟨V, hV, b, hb, h⟩ := (hp s hs x hx O hO).2 hneg
      exact ⟨V, hV, b, hb, Or.inr h⟩
  obtain ⟨W, hW, hxW, hWV⟩ := (isBasis_countableBasis _).mem_nhds_iff.mp hV
  obtain ⟨T, hT⟩ := exists_nat_ge s
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hb
  have hI : Ioo s (s + a n) ⊆ Ioo s (s + b) :=
    fun _ ht => ⟨ht.1, ht.2.trans (add_lt_add_right hn s)⟩
  refine mem_iUnion.mpr ⟨⟨W, hW⟩, mem_iUnion.mpr ⟨T, mem_iUnion.mpr
    ⟨n, ⟨hs, hT⟩, ⟨x, hxW, hx⟩, ?_⟩⟩⟩
  exact hpres.imp (fun h y hy t ht => h y (hWV hy) t (hI ht))
    (fun h y hy t ht => h y (hWV hy) t (hI ht))

end BCF
end

/- BrownianCrystallineFlow.RangeLocal -/
section
open Filter MeasureTheory Set
open scoped NNReal Topology

namespace BCF

variable {N : ℕ}

def RangeBound (ρ : Field N) (g : Force N) (σ : Field N) (w : Signal) (c₀ : ℝ)
    (U : Y N → ℝ) : Prop :=
  0 < c₀ → ∀ T G M : ℝ, 0 < T → 0 ≤ G → 0 ≤ M →
    (∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t) →
    ∀ x : X N, ∀ R : ℝ, 0 < R → ∀ s a : ℝ≥0, 0 < a → (s : ℝ) + (a : ℝ) ≤ T →
    (a : ℝ) ≤ c₀ * R ^ 2 / (64 * (N : ℝ)) →
    (∀ v ∈ Icc s (s + a), G * (a : ℝ) + |w v - w s| ≤ c₀ * R / 4) →
    ∀ l₁ l₂ : ℝ, (∀ y : X N, ρ (y - x) ≤ R → l₁ ≤ U (y, s) ∧ U (y, s) ≤ l₂) →
    ∀ y : X N, ρ (y - x) ≤ R / 4 → ∀ t ∈ Icc s (s + a), l₁ ≤ U (y, t) ∧ U (y, t) ≤ l₂

private theorem exists_range_duration {w : Signal} (hw : GoodPath w) (hN : 2 ≤ N)
    {c₀ R : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R) (G : ℝ) (s : ℝ≥0) :
    ∃ a : ℝ≥0, 0 < a ∧ (a : ℝ) ≤ 1 ∧ (a : ℝ) ≤ c₀ * R ^ 2 / (64 * (N : ℝ)) ∧
      ∀ v ∈ Icc s (s + a), G * (a : ℝ) + |w v - w s| ≤ c₀ * R / 4 := by
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by decide) hN)
  let F (p : ℝ≥0 × ℝ≥0) := G * (p.1 : ℝ) + |w p.2 - w s|
  have hF : Continuous F :=
    (continuous_const.mul (NNReal.continuous_coe.comp continuous_fst)).add
      ((hw.1.comp continuous_snd).sub continuous_const).abs
  have hF0 : F (0, s) < c₀ * R / 4 := by
    simp only [F, NNReal.coe_zero, mul_zero, sub_self, abs_zero, add_zero]
    exact div_pos (mul_pos hc₀ hR) (by norm_num)
  have hsmall : {p | F p ≤ c₀ * R / 4} ∈ 𝓝 (0, s) :=
    (hF.tendsto (0, s)).eventually (eventually_le_nhds hF0)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hsmall
  obtain ⟨b, hb, hbB⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds hB)
  have htime : {a : ℝ≥0 | s + a ≤ b} ∈ 𝓝 0 := by
    have h : Continuous fun a : ℝ≥0 => s + a := continuous_const.add continuous_id
    exact (h.tendsto 0).eventually (eventually_le_nhds (show s + 0 < b by rwa [add_zero]))
  let d := min 1 (c₀ * R ^ 2 / (64 * (N : ℝ)))
  have hd : 0 < d :=
    lt_min zero_lt_one (div_pos (mul_pos hc₀ (pow_pos hR 2)) (mul_pos (by norm_num) hNpos))
  have hcap : {a : ℝ≥0 | (a : ℝ) ≤ d} ∈ 𝓝 0 :=
    (NNReal.continuous_coe.tendsto 0).eventually (eventually_le_nhds hd)
  obtain ⟨a, ha, ha'⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem hA (inter_mem htime hcap)))
  obtain ⟨haA, hab, had⟩ := ha' (right_mem_Icc.mpr ha.le)
  obtain ⟨ha1, haR⟩ := le_min_iff.mp (show (a : ℝ) ≤ d from had)
  refine ⟨a, ha, ha1, haR, fun v hv => ?_⟩
  exact hAB (show (a, v) ∈ A ×ˢ B from ⟨haA, hbB (Icc_subset_Icc le_rfl hab hv)⟩)

theorem signPersistence_of_range {ρ σ : Field N} {g : Force N} {w : Signal} {c₀ : ℝ}
    {U : Y N → ℝ} (hρ : NormData ρ) (hg : LocalForce σ g) (hw : GoodPath w)
    (hu : Continuous U) (hN : 2 ≤ N) (hc₀ : 0 < c₀) (hr : RangeBound ρ g σ w c₀ U) :
    SignPersistence U := by
  intro s _ x hx O hO
  have hslice : Continuous fun y => U (y, s) :=
    hu.comp (continuous_id.prodMk continuous_const)
  have hnear : {y | |U (y, s)| ≤ 1} ∈ 𝓝 x := by
    have hx' : |U (x, s)| < 1 := by rw [hx, abs_zero]; exact zero_lt_one
    exact (hslice.abs.tendsto x).eventually (eventually_le_nhds hx')
  obtain ⟨r, hrpos, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hO hnear)
  obtain ⟨c, _, hc, _, hcmp⟩ := hρ.equiv
  let R := c * r
  have hR : 0 < R := mul_pos hc hrpos
  have hsub (y : X N) (hy : ρ (y - x) ≤ R) : y ∈ O ∧ |U (y, s)| ≤ 1 := by
    apply hball
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_of_mul_le_mul_left ((hcmp (y - x)).1.trans hy) hc
  let V := {y | ρ (y - x) ≤ R / 4}
  have hV : V ∈ 𝓝 x := by
    have hcont : Continuous fun y => ρ (y - x) :=
      hρ.continuous.comp (continuous_id.sub continuous_const)
    have hx' : ρ (x - x) < R / 4 := by
      rw [sub_self, (hρ.2.1 0).mpr rfl]
      exact div_pos hR (by norm_num)
    exact (hcont.tendsto x).eventually (eventually_le_nhds hx')
  have hT : 0 < (s : ℝ) + 1 := add_pos_of_nonneg_of_pos s.coe_nonneg zero_lt_one
  obtain ⟨G, M, hG, hM, hg'⟩ := hg.2 _ hT
  obtain ⟨a, ha, ha1, haR, hosc⟩ := exists_range_duration hw hN hc₀ hR G s
  have hp := hr hc₀ _ G M hT hG hM hg' x R hR s a ha (add_le_add_right ha1 _) haR hosc
  constructor
  · intro hpos
    have h := hp 0 1 fun y hy => ⟨hpos y (hsub y hy).1, (abs_le.mp (hsub y hy).2).2⟩
    exact ⟨V, hV, a, ha, fun y hy t ht => (h y hy t (Ioo_subset_Icc_self ht)).1⟩
  · intro hneg
    have h := hp (-1) 0 fun y hy => ⟨(abs_le.mp (hsub y hy).2).1, hneg y (hsub y hy).1⟩
    exact ⟨V, hV, a, ha, fun y hy t ht => (h y hy t (Ioo_subset_Icc_self ht)).2⟩

end BCF
end

/- BrownianCrystallineFlow.Distance -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ} {σ : Field N} {P Q : Set (X N)}

theorem ed_empty (σ : Field N) (x : X N) : ed σ ∅ x = ∞ := by
  exact iInf_emptyset

theorem ed_le_of_mem (σ : Field N) (x : X N) {y : X N} (hy : y ∈ P) :
    ed σ P x ≤ ENNReal.ofReal (σ (x - y)) := by
  exact iInf₂_le y hy

theorem ed_ne_top (σ : Field N) (hp : P.Nonempty) (x : X N) :
    ed σ P x ≠ ∞ := by
  obtain ⟨y, hy⟩ := hp
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ed_le_of_mem σ x hy)

theorem ed_anti (σ : Field N) (hPQ : P ⊆ Q) (x : X N) :
    ed σ Q x ≤ ed σ P x := by
  exact iInf_le_iInf_of_subset hPQ

theorem le_ed_toReal (hp : P.Nonempty) {x : X N} {r : ℝ} (h : ∀ y ∈ P, r ≤ σ (x - y)) :
    r ≤ (ed σ P x).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal (ed_ne_top σ hp x)).mp
  exact le_iInf₂ fun y hy => ENNReal.ofReal_le_ofReal (h y hy)

theorem ed_toReal_le_of_mem (hσ : NormData σ) (x : X N) {y : X N} (hy : y ∈ P) :
    (ed σ P x).toReal ≤ σ (x - y) := by
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ed_le_of_mem σ x hy)).trans_eq
    (ENNReal.toReal_ofReal (hσ.1 _))

theorem ed_toReal_le_of_mem_closure (hσ : NormData σ) (hc : Continuous σ)
    (x : X N) {y : X N} (hy : y ∈ closure P) :
    (ed σ P x).toReal ≤ σ (x - y) := by
  have hcont : Continuous fun z => σ (x - z) :=
    hc.comp (continuous_const.sub continuous_id)
  exact le_on_closure (f := fun _ => (ed σ P x).toReal) (g := fun z => σ (x - z))
    (fun _ hz => ed_toReal_le_of_mem hσ x hz) continuous_const.continuousOn
    hcont.continuousOn hy

theorem ed_toReal_sub_le (hσ : NormData σ) {P : Set (X N)} (hp : P.Nonempty) (x y : X N) :
    (ed σ P x).toReal - (ed σ P y).toReal ≤ σ (x - y) := by
  apply sub_le_comm.mpr
  refine le_ed_toReal hp fun z hz => sub_le_iff_le_add'.mpr ?_
  refine (ed_toReal_le_of_mem hσ x hz).trans ?_
  exact (sub_add_sub_cancel x y z) ▸ hσ.2.2.2 (x - y) (y - z)

private theorem ed_toReal_zero_of_mem (hσ : NormData σ) {x : X N} (hx : x ∈ P) :
    (ed σ P x).toReal = 0 := by
  refine le_antisymm ((ed_toReal_le_of_mem hσ x hx).trans_eq ?_) ENNReal.toReal_nonneg
  exact (hσ.2.1 _).mpr (sub_self x)

theorem ed_toReal_zero_iff (hσ : NormData σ) (hc : Continuous σ)
    (hlo : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ σ x)
    {P : Set (X N)} (hp : P.Nonempty) (x : X N) :
    (ed σ P x).toReal = 0 ↔ x ∈ closure P := by
  constructor
  · intro hz
    obtain ⟨c, hpos, hbound⟩ := hlo
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    by_contra hn
    have hl : c * ε ≤ (ed σ P x).toReal := by
      refine le_ed_toReal hp fun y hy => ?_
      have hd : ε ≤ dist x y := le_of_not_gt fun h => hn ⟨y, hy, h⟩
      rw [dist_eq_norm] at hd
      exact (mul_le_mul_of_nonneg_left hd hpos.le).trans (hbound _)
    exact (mul_pos hpos hε).not_ge (hl.trans_eq hz)
  · intro hx
    refine le_antisymm ((ed_toReal_le_of_mem_closure hσ hc x hx).trans_eq ?_)
      ENNReal.toReal_nonneg
    exact (hσ.2.1 _).mpr (sub_self x)

theorem sd_compl (σ : Field N) (P : Set (X N)) (x : X N) :
    sd σ Pᶜ x = -sd σ P x := by
  rw [sd, sd, compl_compl, neg_sub]

theorem sd_anti (σ : Field N) (hp : ProperPhase P) (hq : ProperPhase Q) (hPQ : P ⊆ Q)
    (x : X N) : sd σ Q x ≤ sd σ P x := by
  exact sub_le_sub
    (ENNReal.toReal_mono (ed_ne_top σ hp.1 x) (ed_anti σ hPQ x))
    (ENNReal.toReal_mono (ed_ne_top σ hq.2 x) (ed_anti σ (compl_subset_compl_of_subset hPQ) x))

private theorem sigma_neg (hσ : NormData σ) (x : X N) : σ (-x) = σ x := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using hσ.2.2.1 (-1) x

private theorem sigma_sub_comm (hσ : NormData σ) (x y : X N) : σ (y - x) = σ (x - y) := by
  rw [← neg_sub x y, sigma_neg hσ]

private theorem ed_sum_crossing (hσ : NormData σ) (hc : Continuous σ) {x y : X N}
    (hx : x ∉ P) (hy : y ∈ P) :
    (ed σ P x).toReal + (ed σ Pᶜ y).toReal ≤ σ (x - y) := by
  let γ : ℝ → X N := fun t => y + t • (x - y)
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hseg : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image γ hγ.continuousOn
  have hy0 : y ∈ γ '' Icc 0 1 := ⟨0, left_mem_Icc.mpr zero_le_one, by simp [γ]⟩
  have hx1 : x ∈ γ '' Icc 0 1 := ⟨1, right_mem_Icc.mpr zero_le_one, by simp [γ]⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, hfr⟩ :=
    hseg.inter_frontier_nonempty (V := P) ⟨y, hy0, hy⟩ ⟨x, hx1, hx⟩
  rw [frontier_eq_closure_inter_closure] at hfr
  refine (add_le_add (ed_toReal_le_of_mem_closure hσ hc x hfr.1)
    (ed_toReal_le_of_mem_closure hσ hc y hfr.2)).trans_eq ?_
  have hxγ : x - γ t = (1 - t) • (x - y) := by
    dsimp [γ]
    rw [sub_add_eq_sub_sub, sub_smul, one_smul]
  have hyγ : y - γ t = -(t • (x - y)) := sub_add_cancel_left _ _
  rw [hxγ, hyγ, sigma_neg hσ, hσ.2.2.1, hσ.2.2.1,
    abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1, sub_mul, one_mul, sub_add_cancel]

private theorem sd_sub_le (hσ : NormData σ) (hc : Continuous σ) (hp : ProperPhase P)
    (x y : X N) : sd σ P x - sd σ P y ≤ σ (x - y) := by
  unfold sd
  rw [sub_sub_sub_comm, sub_eq_add_neg (_ - _), neg_sub]
  by_cases hx : x ∈ P
  · rw [ed_toReal_zero_of_mem hσ hx, zero_sub, add_comm, ← sub_eq_add_neg]
    exact (sub_le_self _ ENNReal.toReal_nonneg).trans
      ((ed_toReal_sub_le hσ hp.2 y x).trans_eq (sigma_sub_comm hσ x y))
  by_cases hy : y ∈ P
  · rw [ed_toReal_zero_of_mem hσ (P := Pᶜ) hx, ed_toReal_zero_of_mem hσ hy, sub_zero, sub_zero]
    exact ed_sum_crossing hσ hc hx hy
  · rw [ed_toReal_zero_of_mem hσ (P := Pᶜ) hy, zero_sub, ← sub_eq_add_neg]
    exact (sub_le_self _ ENNReal.toReal_nonneg).trans (ed_toReal_sub_le hσ hp.1 x y)

theorem sd_lipschitz (hσ : NormData σ) (hc : Continuous σ)
    {P : Set (X N)} (hp : ProperPhase P) (x y : X N) :
    |sd σ P x - sd σ P y| ≤ σ (x - y) := by
  exact abs_sub_le_iff.mpr ⟨sd_sub_le hσ hc hp x y,
    (sd_sub_le hσ hc hp y x).trans_eq (sigma_sub_comm hσ x y)⟩

theorem sd_nonpos_iff (hσ : NormData σ) (hc : Continuous σ)
    (hlo : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ σ x)
    {P : Set (X N)} (hp : ProperPhase P) (x : X N) :
    sd σ P x ≤ 0 ↔ x ∈ closure P := by
  rw [sd, sub_nonpos, ← ed_toReal_zero_iff hσ hc hlo hp.1]
  constructor
  · intro h
    by_cases hx : x ∈ P
    · exact ed_toReal_zero_of_mem hσ hx
    · exact le_antisymm (h.trans_eq (ed_toReal_zero_of_mem hσ (P := Pᶜ) hx))
        ENNReal.toReal_nonneg
  · intro h
    rw [h]
    exact ENNReal.toReal_nonneg

theorem sd_nonneg_iff (hσ : NormData σ) (hc : Continuous σ)
    (hlo : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ σ x)
    {P : Set (X N)} (hp : ProperPhase P) (x : X N) :
    0 ≤ sd σ P x ↔ x ∈ closure Pᶜ := by
  have hp' : ProperPhase Pᶜ := ⟨hp.2, by rw [compl_compl]; exact hp.1⟩
  rw [← neg_nonpos, ← sd_compl σ P x]
  exact sd_nonpos_iff hσ hc hlo hp' x

theorem sd_neg_iff (hσ : NormData σ) (hc : Continuous σ)
    (hlo : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ σ x)
    {P : Set (X N)} (hp : ProperPhase P) (x : X N) :
    sd σ P x < 0 ↔ x ∈ interior P := by
  rw [← not_le, sd_nonneg_iff hσ hc hlo hp, interior_eq_compl_closure_compl, mem_compl_iff]

theorem sd_pos_iff (hσ : NormData σ) (hc : Continuous σ)
    (hlo : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ σ x)
    {P : Set (X N)} (hp : ProperPhase P) (x : X N) :
    0 < sd σ P x ↔ x ∈ interior Pᶜ := by
  rw [← not_le, sd_nonpos_iff hσ hc hlo hp, interior_compl, mem_compl_iff]

theorem sd_zero_iff (hσ : NormData σ) (hc : Continuous σ)
    (hlo : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ σ x)
    {P : Set (X N)} (hp : ProperPhase P) (x : X N) :
    sd σ P x = 0 ↔ x ∈ frontier P := by
  rw [le_antisymm_iff, sd_nonpos_iff hσ hc hlo hp, sd_nonneg_iff hσ hc hlo hp,
    frontier_eq_closure_inter_closure, mem_inter_iff]

theorem sd_closures (hσ : NormData σ) (hc : Continuous σ)
    (hlo : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ σ x) {P : Set (X N)} (hp : ProperPhase P)
    (hreg : P = closure (interior P)) : Closures (sd σ P) := by
  have hclosed : IsClosed P := by rw [hreg]; exact isClosed_closure
  simp only [Closures, sd_neg_iff hσ hc hlo hp, sd_nonpos_iff hσ hc hlo hp,
    sd_pos_iff hσ hc hlo hp, sd_nonneg_iff hσ hc hlo hp]
  exact ⟨hreg.symm.trans hclosed.closure_eq.symm,
    congrArg closure hclosed.isOpen_compl.interior_eq⟩

theorem signedDistanceLaws (hσ : NormData σ) (hc : Continuous σ)
    (hlo : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ σ x) {P : Set (X N)} (hp : ProperPhase P) :
    (∀ x, ed σ ∅ x = ∞) ∧
    (∀ x y, |sd σ P x - sd σ P y| ≤ σ (x - y)) ∧
    (∀ Q, ProperPhase Q → P ⊆ Q → ∀ x, sd σ Q x ≤ sd σ P x) ∧
    (∀ x, sd σ Pᶜ x = -sd σ P x) ∧
    {x | sd σ P x ≤ 0} = closure P ∧ {x | 0 ≤ sd σ P x} = closure Pᶜ ∧
    {x | sd σ P x < 0} = interior P ∧ {x | 0 < sd σ P x} = interior Pᶜ ∧
    {x | sd σ P x = 0} = frontier P ∧
    (P = closure (interior P) → Closures (sd σ P)) := by
  exact ⟨ed_empty σ, sd_lipschitz hσ hc hp, fun _ hq hPQ => sd_anti σ hp hq hPQ,
    sd_compl σ P, Set.ext (sd_nonpos_iff hσ hc hlo hp), Set.ext (sd_nonneg_iff hσ hc hlo hp),
    Set.ext (sd_neg_iff hσ hc hlo hp), Set.ext (sd_pos_iff hσ hc hlo hp),
    Set.ext (sd_zero_iff hσ hc hlo hp), sd_closures hσ hc hlo hp⟩

end BCF
end
end

/- BrownianCrystallineFlow.Trace -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

variable {σ f : Field N} {J : Solver N} {g : Force N} {w : Signal}
    {U V : Y N → ℝ}

theorem levels_zero (h : ℝ) (x : X N) :
    levels σ J g f w h (x,0) = Ici (f x) := by
  ext l
  simp [levels, closedPhase]

theorem HasLimit.trace (hu : HasLimit σ J g f w U) (x : X N) :
    U (x, 0) = f x := by
  have h := hu.2.tendsto_comp (x := (x,0)) hu.1.continuousAt tendsto_const_nhds
  apply tendsto_nhds_unique h
  simp only [levels_zero, csInf_Ici]
  exact tendsto_const_nhds

theorem HasLimit.unique (hu : HasLimit σ J g f w U) (hv : HasLimit σ J g f w V) :
    U = V := by
  funext p
  exact tendsto_nhds_unique (hu.2.tendsto_comp (x := p) hu.1.continuousAt tendsto_const_nhds)
    (hv.2.tendsto_comp (x := p) hv.1.continuousAt tendsto_const_nhds)

theorem initialSlice {E : Set (X N)} (hσ : NormData σ) (he : Initial σ E)
    (hu : HasLimit σ J g (sd σ E) w U) : Slice U 0 := by
  obtain ⟨c, _, hc, _, h⟩ := hσ.equiv
  unfold Slice
  rw [show (fun x => U (x,0)) = sd σ E from funext hu.trace]
  exact sd_closures hσ hσ.continuous ⟨c, hc, fun x => (h x).1⟩ he.1 he.2.1

theorem initialClosedPhase {E : Set (X N)} (hσ : NormData σ) (he : Initial σ E)
    (h : ℝ) : closedPhase σ J g (sd σ E) w h 0 0 = E := by
  obtain ⟨c, _, hc, _, hlo⟩ := hσ.equiv
  have hcE : IsClosed E := by rw [he.2.1]; exact isClosed_closure
  change {x | sd σ E x ≤ 0} = E
  ext x
  rw [mem_ofPred_eq, sd_nonpos_iff hσ hσ.continuous
    ⟨c, hc, fun y => (hlo y).1⟩ he.1, hcE.closure_eq]

end BCF
end
end

/- BrownianCrystallineFlow.Pilot -/
section
/-!
Five reductions for Brownian forcing and nonfattening in crystalline mean
curvature flow, pp. 9–10. These are abstract lemmas. They do not construct
the flow or establish the hypotheses for its extrema or discrete phases.
Lean 4.37.0, Mathlib b19a33db, Tau Ceti 8da081f3.
-/

open Filter MeasureTheory Set Topology
open scoped ProbabilityTheory

namespace CrystallinePilot

/-- Last step of Proposition 3.2. The increasing filtration must reveal the
event in the limit. The uniform deficit p must be strictly positive. -/
theorem null_of_condExp_indicator_gap {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (ℱ : Filtration ℕ m)
    {A : Set Ω} (hA : MeasurableSet[⨆ n, ℱ n] A)
    {p : ℝ} (hp : 0 < p)
    (hgap : ∀ n : ℕ, ∀ᵐ ω ∂μ, (μ[A.indicator (fun _ => (1 : ℝ)) | ℱ n]) ω ≤ 1 - p) :
    μ A = 0 := by
  have hm : (⨆ n, ℱ n) ≤ m := iSup_le fun n => ℱ.le n
  have hi : Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator (hm A hA)
  have ht := hi.tendsto_ae_condExp (ℱ := ℱ) (stronglyMeasurable_const.indicator hA)
  have hnot : ∀ᵐ ω ∂μ, ω ∉ A := by
    filter_upwards [ht, ae_all_iff.mpr hgap] with ω hω hbound
    intro ha
    have hle : A.indicator (fun _ => (1 : ℝ)) ω ≤ 1 - p :=
      le_of_tendsto hω (Eventually.of_forall hbound)
    rw [Set.indicator_of_mem ha] at hle
    exact (sub_lt_self (1 : ℝ) hp).not_ge hle
  simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnot

/-- Positive-time part of (1.4) from the two conclusions of (3.3) on
a countable family of test sets. For the paper, Y is positive space-time
and the tests are closed rational boxes. IsLeast and IsGreatest include
attainment, so no numerical convention for an empty extremum is needed. -/
theorem closures_of_no_zero_extrema {Ω Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Y] {μ : Measure Ω} (U : Ω → Y → ℝ) (D : ℕ → Set Y)
    (hb : ∀ y, ∀ W ∈ 𝓝 y, ∃ n, y ∈ D n ∧ D n ⊆ W)
    (hc : ∀ᵐ ω ∂μ, Continuous (U ω))
    (hmin : ∀ n, ∀ᵐ ω ∂μ, ¬IsLeast (U ω '' D n) 0)
    (hmax : ∀ n, ∀ᵐ ω ∂μ, ¬IsGreatest (U ω '' D n) 0) :
    ∀ᵐ ω ∂μ, closure {y | U ω y < 0} = {y | U ω y ≤ 0} ∧
      closure {y | 0 < U ω y} = {y | 0 ≤ U ω y} := by
  filter_upwards [hc, ae_all_iff.mpr hmin, ae_all_iff.mpr hmax] with ω h hlo hhi
  constructor
  · refine Subset.antisymm (closure_minimal (fun y hy => (show U ω y < 0 from hy).le)
      (isClosed_le h continuous_const)) ?_
    intro y hy
    rcases (show U ω y ≤ 0 from hy).eq_or_lt with he | hl
    · apply mem_closure_iff.mpr
      intro W hW hyW
      obtain ⟨n, hyn, hn⟩ := hb y W (hW.mem_nhds hyW)
      by_contra hnz
      refine hlo n ⟨⟨y, hyn, he⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact le_of_not_gt fun hneg => hnz ⟨z, hn hz, hneg⟩
    · exact subset_closure hl
  · refine Subset.antisymm (closure_minimal (fun y hy => (show 0 < U ω y from hy).le)
      (isClosed_le continuous_const h)) ?_
    intro y hy
    rcases (show 0 ≤ U ω y from hy).eq_or_lt with he | hl
    · apply mem_closure_iff.mpr
      intro W hW hyW
      obtain ⟨n, hyn, hn⟩ := hb y W (hW.mem_nhds hyW)
      by_contra hnz
      refine hhi n ⟨⟨y, hyn, he.symm⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact le_of_not_gt fun hpos => hnz ⟨z, hn hz, hpos⟩
    · exact subset_closure hl

/-- Pathwise deduction of (1.3). Take I to be the positive time axis.
The second hypothesis isolates the zero-range consequence of Proposition 2.4.
It needs an open space-time patch, not a time interval of uniform length. -/
theorem nonfattening_of_persistence {X I : Type*} [TopologicalSpace X]
    [TopologicalSpace I] (u : X × I → ℝ)
    (hs : closure {z | u z < 0} = {z | u z ≤ 0})
    (hp : ∀ t : I, ∀ O : Set X, IsOpen O → O.Nonempty →
      (∀ x ∈ O, u (x, t) = 0) →
      ∃ V : Set X, ∃ J : Set I, IsOpen V ∧ V.Nonempty ∧ IsOpen J ∧ J.Nonempty ∧
        ∀ x ∈ V, ∀ s ∈ J, u (x, s) = 0) :
    ∀ t : I, interior {x | u (x, t) = 0} = ∅ := by
  intro t
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨V, J, hV, ⟨y, hy⟩, hJ, ⟨s, hsJ⟩, hz⟩ :=
    hp t (interior {x | u (x, t) = 0}) isOpen_interior ⟨x, hx⟩
      (fun _ hw => interior_subset hw)
  have hc : (y, s) ∈ closure {z | u z < 0} := by
    rw [hs]
    exact (hz y hy s hsJ).le
  obtain ⟨⟨z, v⟩, ⟨hzV, hvJ⟩, hneg⟩ :=
    mem_closure_iff.mp hc (V ×ˢ J) (hV.prod hJ) ⟨hy, hsJ⟩
  exact (hz z hzV v hvJ).not_lt hneg

/-- Combination on positive space-time. The event is chosen before the
time. The two conditions on extrema and the persistence property still
have to be proved for the concrete evolution. -/
theorem ae_all_times_nonfattening {Ω X I : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [TopologicalSpace I] {μ : Measure Ω}
    (U : Ω → X × I → ℝ) (D : ℕ → Set (X × I))
    (hb : ∀ y, ∀ W ∈ 𝓝 y, ∃ n, y ∈ D n ∧ D n ⊆ W)
    (hc : ∀ᵐ ω ∂μ, Continuous (U ω))
    (hmin : ∀ n, ∀ᵐ ω ∂μ, ¬IsLeast (U ω '' D n) 0)
    (hmax : ∀ n, ∀ᵐ ω ∂μ, ¬IsGreatest (U ω '' D n) 0)
    (hp : ∀ᵐ ω ∂μ, ∀ t : I, ∀ O : Set X, IsOpen O → O.Nonempty →
      (∀ x ∈ O, U ω (x, t) = 0) →
      ∃ V : Set X, ∃ J : Set I, IsOpen V ∧ V.Nonempty ∧ IsOpen J ∧ J.Nonempty ∧
        ∀ x ∈ V, ∀ s ∈ J, U ω (x, s) = 0) :
    ∀ᵐ ω ∂μ, ∀ t : I, interior {x | U ω (x, t) = 0} = ∅ := by
  filter_upwards [closures_of_no_zero_extrema U D hb hc hmin hmax, hp] with ω hs hpω
  exact nonfattening_of_persistence (U ω) hs.1 hpω

/-- Final set-convergence argument in Theorem 1.1. The discrete functions
need not be continuous. The set at level zero can use any intermediate
threshold. Apply separately to the opposite sign for the complement. -/
theorem phase_kuratowski_limit {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {U : ℕ → X → ℝ} {u : X → ℝ} {A : ℕ → Set X}
    (hu : Continuous u) (hlim : TendstoLocallyUniformly U u atTop)
    (hstrict : ∀ n, {x | U n x < 0} ⊆ A n)
    (hweak : ∀ n, A n ⊆ {x | U n x ≤ 0})
    (hcl : closure {x | u x < 0} = {x | u x ≤ 0}) :
    TauCeti.IsKuratowskiLimit atTop A {x | u x ≤ 0} := by
  apply TauCeti.isKuratowskiLimit_iff_outerLimit_subset_and_subset_innerLimit.mpr
  constructor
  · intro x hx
    obtain ⟨φ, hφ, y, hy, hyx⟩ := TauCeti.mem_outerLimit_iff_exists_seq.mp hx
    have hsub : TendstoLocallyUniformly (fun k => U (φ k)) u atTop := by
      intro v hv z
      obtain ⟨s, hs, hvs⟩ := hlim v hv z
      exact ⟨s, hs, hφ.tendsto_atTop.eventually hvs⟩
    exact le_of_tendsto (hsub.tendsto_comp hu.continuousAt hyx)
      (Eventually.of_forall fun k => hweak (φ k) (hy k))
  · rw [← hcl]
    refine closure_minimal ?_ (TauCeti.isClosed_innerLimit atTop A)
    intro x hx
    have hux : u x < 0 := hx
    have hconv : Tendsto (fun n => U n x) atTop (𝓝 (u x)) :=
      hlim.tendsto_comp hu.continuousAt tendsto_const_nhds
    exact TauCeti.mem_innerLimit_of_tendsto (u := fun _ => x)
      ((hconv.eventually (gt_mem_nhds hux)).mono fun n hn => hstrict n hn)
      tendsto_const_nhds

end CrystallinePilot
end

/- BrownianCrystallineFlow.Limits -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

variable {σ f : Field N} {J : Solver N} {g : Force N} {w : Signal}
    {U : Y N → ℝ} {a : ℝ}

theorem levelSandwich (p : Y N) (l : ℝ)
    (hne : (levels σ J g f w a p).Nonempty) (hb : BddBelow (levels σ J g f w a p))
    (hord : ∀ b c, b ≤ c → b ∈ levels σ J g f w a p → c ∈ levels σ J g f w a p) :
    (sInf (levels σ J g f w a p) < l → l ∈ levels σ J g f w a p) ∧
    (l ∈ levels σ J g f w a p → sInf (levels σ J g f w a p) ≤ l) := by
  refine ⟨fun h => ?_, csInf_le hb⟩
  obtain ⟨b, hb', hbl⟩ := exists_lt_of_csInf_lt hne h
  exact hord b l hbl.le hb'

def Trapped (σ : Field N) (J : Solver N) (g : Force N) (f : Field N)
    (v : Signal) (h : ℝ) (P : ℕ → Set (X N)) : Prop :=
  ∀ j, ∀ l : ℝ, 0 < l →
    closedPhase σ J g f v h (-l) j ⊆ P j ∧ P j ⊆ closedPhase σ J g f v h l j

theorem allowedSigns {P : ℕ → Set (X N)} (hp : Trapped σ J g f w a P)
    (p : Y N) (hne : (levels σ J g f w a p).Nonempty)
    (hb : BddBelow (levels σ J g f w a p)) :
    (sInf (levels σ J g f w a p) < 0 → p.1 ∈ P ⌊(p.2 : ℝ) / a⌋₊) ∧
    (p.1 ∈ P ⌊(p.2 : ℝ) / a⌋₊ → sInf (levels σ J g f w a p) ≤ 0) := by
  constructor
  · intro hn
    obtain ⟨l, hl, hlt⟩ := exists_lt_of_csInf_lt hne hn
    have h := (hp ⌊(p.2 : ℝ) / a⌋₊ (-l) (neg_pos.mpr hlt)).1
    rw [neg_neg] at h
    exact h hl
  · intro hin
    by_contra! h
    obtain ⟨l, hl, hlt⟩ := exists_between h
    have hm : l ∈ levels σ J g f w a p := (hp _ l hl).2 hin
    exact hlt.not_ge (csInf_le hb hm)

theorem bothPhaseLimits (hu : Continuous U) (hc : Closures U)
    (hf : ∀ v, GoodPath v → ∀ h : ℝ, 0 < h → ∀ p,
      (levels σ J g f v h p).Nonempty ∧ BddBelow (levels σ J g f v h p))
    (hs : ∀ v, GoodPath v → ∀ h : ℝ, 0 < h → ∀ P,
      Allowed σ J g f v h P → Trapped σ J g f v h P)
    (hm : ∀ (h : ℕ → ℝ) (v : ℕ → Signal), (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
      (∀ n, GoodPath (v n)) → TendstoLocallyUniformly v w atTop →
      TendstoLocallyUniformly (fun n p => sInf (levels σ J g f (v n) (h n) p)) U atTop) :
    BothLimits σ J g f w U := by
  intro h v P hh hlim hv hvw hP
  let V := fun n p => sInf (levels σ J g f (v n) (h n) p)
  have ht : TendstoLocallyUniformly V U atTop := hm h v hh hlim hv hvw
  have hb (n : ℕ) (p : Y N) :
      (V n p < 0 → p ∈ Tracks h P n) ∧ (p ∈ Tracks h P n → V n p ≤ 0) := by
    obtain ⟨hne, hb⟩ := hf _ (hv n) _ (hh n) p
    exact allowedSigns (hs _ (hv n) _ (hh n) _ (hP n)) p hne hb
  refine ⟨CrystallinePilot.phase_kuratowski_limit hu ht
    (fun n p => (hb n p).1) (fun n p => (hb n p).2) hc.1, ?_⟩
  have hn : TendstoLocallyUniformly (fun n p => -V n p) (-U) atTop := by
    simpa only [Metric.tendstoLocallyUniformly_iff, Pi.neg_apply, dist_neg_neg] using ht
  have hc' : closure {p | (-U) p < 0} = {p | (-U) p ≤ 0} := by
    simpa only [Pi.neg_apply, neg_lt_zero, neg_nonpos] using hc.2
  have hk := CrystallinePilot.phase_kuratowski_limit (A := fun n => (Tracks h P n)ᶜ)
    hu.neg hn (fun n p hneg hin => (neg_lt_zero.mp hneg).not_ge ((hb n p).2 hin))
      (fun n p hnot => neg_nonpos.mpr (le_of_not_gt fun hlt => hnot ((hb n p).1 hlt))) hc'
  simpa only [Pi.neg_apply, neg_nonpos] using hk

end BCF
end
end

/- BrownianCrystallineFlow.Closures -/
section
open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

noncomputable section
namespace BCF

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def NoZeroExtrema (U : Ω → C(Y N, ℝ)) (μ : Measure Ω) : Prop :=
  ∀ K : Set (Y N), IsCompact K → K.Nonempty → (∀ p ∈ K, 0 < p.2) →
    ∀ᵐ ξ ∂μ, ¬IsLeast (U ξ '' K) 0 ∧ ¬IsGreatest (U ξ '' K) 0

theorem compactTests (Z : Type*) [MetricSpace Z] [SecondCountableTopology Z]
    [LocallyCompactSpace Z] [Nonempty Z] :
    ∃ D : ℕ → Set Z, (∀ n, IsCompact (D n) ∧ (D n).Nonempty) ∧
      ∀ y : Z, ∀ W ∈ 𝓝 y, ∃ n, y ∈ D n ∧ D n ⊆ W := by
  let B := {K ∈ closure '' countableBasis Z | IsCompact K ∧ K.Nonempty}
  have hcount : B.Countable :=
    ((countable_countableBasis Z).image closure).mono (sep_subset _ _)
  have hb (y : Z) (W : Set Z) (hW : W ∈ 𝓝 y) : ∃ K ∈ B, y ∈ K ∧ K ⊆ W := by
    obtain ⟨L, ⟨hyL, hL⟩, hLW⟩ := (compact_basis_nhds y).mem_iff.mp hW
    obtain ⟨V, hV, hyV, hVL⟩ := (isBasis_countableBasis Z).mem_nhds_iff.mp hyL
    have hsub := closure_minimal hVL hL.isClosed
    have hy : y ∈ closure V := subset_closure hyV
    exact ⟨closure V, ⟨⟨V, hV, rfl⟩, hL.of_isClosed_subset isClosed_closure hsub, ⟨y, hy⟩⟩,
      hy, hsub.trans hLW⟩
  obtain ⟨z⟩ := ‹Nonempty Z›
  obtain ⟨K, hK, -⟩ := hb z univ univ_mem
  obtain ⟨D, hD⟩ := hcount.exists_eq_range ⟨K, hK⟩
  refine ⟨D, fun n => ?_, fun y W hW => ?_⟩
  · have hn : D n ∈ B := by rw [hD]; exact mem_range_self n
    exact hn.2
  · obtain ⟨L, hL, hyL, hLW⟩ := hb y W hW
    rw [hD] at hL
    obtain ⟨n, rfl⟩ := hL
    exact ⟨n, hyL, hLW⟩

variable {U : Ω → C(Y N, ℝ)} {μ : Measure Ω}

private theorem closures_comp_positive {Z : Type*} [MetricSpace Z] [SecondCountableTopology Z]
    [LocallyCompactSpace Z] [Nonempty Z] (h : NoZeroExtrema U μ)
    (e : Z → Y N) (he : Continuous e) (hpos : ∀ z, 0 < (e z).2) :
    ∀ᵐ ξ ∂μ, Closures (fun z => U ξ (e z)) := by
  obtain ⟨D, hD, hb⟩ := compactTests Z
  have htest (n : ℕ) : ∀ᵐ ξ ∂μ, ¬IsLeast ((fun z => U ξ (e z)) '' D n) 0 ∧
      ¬IsGreatest ((fun z => U ξ (e z)) '' D n) 0 := by
    have ht := h (e '' D n) ((hD n).1.image he) ((hD n).2.image e) (by
      rintro _ ⟨z, _, rfl⟩
      exact hpos z)
    simpa only [Set.image_image] using ht
  exact CrystallinePilot.closures_of_no_zero_extrema (fun ξ z => U ξ (e z)) D hb
    (ae_of_all _ fun ξ => (U ξ).continuous.comp he)
    (fun n => (htest n).mono fun _ ht => ht.1)
    (fun n => (htest n).mono fun _ ht => ht.2)

theorem fixedTimeClosures (h : NoZeroExtrema U μ) :
    ∀ t : ℝ≥0, 0 < t → ∀ᵐ ξ ∂μ, Slice (U ξ) t := by
  intro t ht
  exact closures_comp_positive h (fun x : X N => (x, t))
    (continuous_id.prodMk continuous_const) (fun _ => ht)

private theorem lift_closures {Z : Type*} [TopologicalSpace Z] (u : Y N → ℝ)
    (e : Z → Y N) (he : Continuous e) (hc : Closures (fun z => u (e z))) (z : Z) :
    (u (e z) ≤ 0 → e z ∈ closure {p | u p < 0}) ∧
    (0 ≤ u (e z) → e z ∈ closure {p | 0 < u p}) := by
  constructor
  · intro h
    have hz : z ∈ closure {z | u (e z) < 0} := by rw [hc.1]; exact h
    exact he.closure_preimage_subset {p | u p < 0} hz
  · intro h
    have hz : z ∈ closure {z | 0 < u (e z)} := by rw [hc.2]; exact h
    exact he.closure_preimage_subset {p | 0 < u p} hz

theorem spaceTimeClosures (h : NoZeroExtrema U μ) (h0 : ∀ᵐ ξ ∂μ, Slice (U ξ) 0) :
    ∀ᵐ ξ ∂μ, Closures (U ξ) := by
  let P := {p : Y N | 0 < p.2}
  have hopen : IsOpen P := isOpen_lt continuous_const continuous_snd
  have : LocallyCompactSpace P := hopen.locallyCompactSpace
  have : Nonempty P := ⟨⟨(0, 1), (zero_lt_one : (0 : ℝ≥0) < 1)⟩⟩
  have hp := closures_comp_positive h (fun p : P => p.val) continuous_subtypeVal
    (fun p => p.property)
  filter_upwards [h0, hp] with ξ hzero hpos
  have hsign (p : Y N) :
      (U ξ p ≤ 0 → p ∈ closure {q | U ξ q < 0}) ∧
      (0 ≤ U ξ p → p ∈ closure {q | 0 < U ξ q}) := by
    obtain ⟨x, t⟩ := p
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with ht | ht
    · subst t
      exact lift_closures (U ξ) (fun x : X N => (x, 0))
        (continuous_id.prodMk continuous_const) hzero x
    · exact lift_closures (U ξ) (fun p : P => p.val) continuous_subtypeVal hpos ⟨(x, t), ht⟩
  constructor
  · exact Subset.antisymm (closure_minimal (fun p hp => (show U ξ p < 0 from hp).le)
      (isClosed_le (U ξ).continuous continuous_const)) (fun p => (hsign p).1)
  · exact Subset.antisymm (closure_minimal (fun p hp => (show 0 < U ξ p from hp).le)
      (isClosed_le continuous_const (U ξ).continuous)) (fun p => (hsign p).2)

end BCF
end
end

/- BrownianCrystallineFlow.Consequences -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

theorem zeroPatch {u : Y N → ℝ} (hp : SignPersistence u) {s : ℝ≥0} (hs : 0 < s)
    {x : X N} (hx : x ∈ interior {y | u (y,s) = 0}) :
    ∃ V ∈ 𝓝 x, ∃ t : ℝ≥0, s < t ∧ ∀ y ∈ V, ∀ r ∈ Ioo s t, u (y,r) = 0 := by
  have H := hp s hs x (interior_subset hx) _ (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨V,hV,a,ha,hpos⟩ := H.1 (fun _ hy => (show u (_, s) = 0 from hy).ge)
  obtain ⟨W,hW,b,hb,hneg⟩ := H.2 (fun _ hy => (show u (_, s) = 0 from hy).le)
  refine ⟨V ∩ W, inter_mem hV hW, min (s+a) (s+b),
    lt_min (lt_add_of_pos_right _ ha) (lt_add_of_pos_right _ hb), ?_⟩
  intro y hy r hr
  exact le_antisymm (hneg y hy.2 r ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩)
    (hpos y hy.1 r ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩)

theorem noFattening {u : Y N → ℝ} (hc : Closures u) (hp : SignPersistence u) :
    NoInterior u := by
  intro s hs
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨V, hV, t, ht, hzero⟩ := zeroPatch hp hs hx
  obtain ⟨r, hr, hrt⟩ := exists_between ht
  have hm : (x,r) ∈ closure {p | u p < 0} := by
    rw [hc.1]
    exact (hzero x (mem_of_mem_nhds hV) r ⟨hr, hrt⟩).le
  obtain ⟨⟨y,q⟩, ⟨hy,hq⟩, hn⟩ :=
    mem_closure_iff_nhds.mp hm _ (prod_mem_nhds hV (Ioo_mem_nhds hr hrt))
  exact (hzero y hy q hq).not_lt hn

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {σ : Field N} {E : Set (X N)} {g : Force N} {J : Solver N}
    {w : Ω → Signal} {U : Ω → C(Y N, ℝ)}

def MeshStability (σ : Field N) (J : Solver N) (g : Force N) (f : Field N)
    (b : Signal) (u : Y N → ℝ) : Prop :=
  ∀ (h : ℕ → ℝ) (v : ℕ → Signal), (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
    (∀ n, GoodPath (v n)) → TendstoLocallyUniformly v b atTop →
    TendstoLocallyUniformly (fun n p => sInf (levels σ J g f (v n) (h n) p)) u atTop

theorem simultaneousConsequences
    (hσ : NormData σ) (he : Initial σ E)
    (hfinite : ∀ v, GoodPath v → ∀ h : ℝ, 0 < h → ∀ p,
      (levels σ J g (sd σ E) v h p).Nonempty ∧ BddBelow (levels σ J g (sd σ E) v h p))
    (htrap : ∀ v, GoodPath v → ∀ h : ℝ, 0 < h → ∀ P,
      Allowed σ J g (sd σ E) v h P → Trapped σ J g (sd σ E) v h P)
    (hlim : ∀ᵐ ξ ∂μ, GoodPath (w ξ) ∧ HasLimit σ J g (sd σ E) (w ξ) (U ξ) ∧
      MeshStability σ J g (sd σ E) (w ξ) (U ξ) ∧ SignPersistence (U ξ))
    (hatom : NoZeroExtrema U μ) :
    (∃ A : Set Ω, MeasurableSet A ∧ μ A = 1 ∧ ∀ ξ ∈ A,
      GoodPath (w ξ) ∧ Evolution σ J g (sd σ E) (w ξ) (U ξ) ∧
      NoInterior (U ξ) ∧ Closures (U ξ) ∧ BothLimits σ J g (sd σ E) (w ξ) (U ξ) ∧
      CountableFailures (U ξ)) ∧
    ∀ t : ℝ≥0, 0 < t → ∀ᵐ ξ ∂μ, Slice (U ξ) t := by
  refine ⟨?_, fixedTimeClosures hatom⟩
  have h0 := hlim.mono fun _ h => initialSlice hσ he h.2.1
  have hboth := hlim.and (spaceTimeClosures hatom h0)
  obtain ⟨S, hsub, hS, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hboth)
  refine ⟨Sᶜ, hS.compl, (prob_compl_eq_one_iff hS).mpr hnull, fun ξ hξ => ?_⟩
  have h : (GoodPath (w ξ) ∧ HasLimit σ J g (sd σ E) (w ξ) (U ξ) ∧
      MeshStability σ J g (sd σ E) (w ξ) (U ξ) ∧ SignPersistence (U ξ)) ∧ Closures (U ξ) :=
    Classical.byContradiction fun hn => hξ (hsub hn)
  obtain ⟨⟨hw, hu, hm, hp⟩, hc⟩ := h
  exact ⟨hw, ⟨hfinite _ hw, hu, hu.trace⟩, noFattening hc hp, hc,
    bothPhaseLimits hu.1 hc hfinite htrap hm, countableBadSlices _ hu.1 hc hp⟩

end BCF
end
end

/- BrownianCrystallineFlow.Separation -/
section
open Set
open scoped ENNReal

noncomputable section
namespace BCF
variable {N : ℕ} {σ : Field N} {P Q E : Set (X N)} {D : ℝ}

private theorem sd_outside_eq (hσ : NormData σ) {x : X N} (hx : x ∉ P) :
    sd σ P x = (ed σ P x).toReal := by
  have hz : (ed σ Pᶜ x).toReal = 0 := by
    refine le_antisymm ((ed_toReal_le_of_mem hσ x (P := Pᶜ) hx).trans_eq ?_)
      ENNReal.toReal_nonneg
    exact (hσ.2.1 _).mpr (sub_self x)
  rw [sd, hz, sub_zero]

private theorem separated_not_mem (hσ : NormData σ) (hd : 0 < D)
    (hsep : ∀ x ∈ P, ∀ y ∈ Q, D ≤ σ (x - y)) {x : X N} (hx : x ∈ P) :
    x ∉ Q := fun hy => hd.not_ge ((hsep x hx x hy).trans_eq ((hσ.2.1 _).mpr (sub_self x)))

private theorem gap_outside (hσ : NormData σ) (hp : ProperPhase P) (hq : ProperPhase Q)
    (hd : 0 < D) (hsep : ∀ x ∈ P, ∀ y ∈ Q, D ≤ σ (x - y)) {x : X N} (hx : x ∉ P) :
    D ≤ sd σ P x + sd σ Q x := by
  rw [sd_outside_eq hσ hx, ← sub_le_iff_le_add]
  refine le_ed_toReal hp.1 fun y hy => ?_
  have hbound : D ≤ sd σ Q y := by
    rw [sd_outside_eq hσ (separated_not_mem hσ hd hsep hy)]
    exact le_ed_toReal hq.1 (hsep y hy)
  exact (sub_le_sub hbound le_rfl).trans
    (abs_sub_le_iff.mp (sd_lipschitz hσ hσ.continuous hq x y)).2

theorem signedDistanceGap (hσ : NormData σ) (hp : ProperPhase P) (hq : ProperPhase Q)
    (hD : (0 < D ∧ ∀ x ∈ P, ∀ y ∈ Q, D ≤ σ (x - y)) ∨ (D = 0 ∧ Q = Pᶜ)) (x : X N) :
    D ≤ sd σ P x + sd σ Q x := by
  rcases hD with ⟨hd, hsep⟩ | ⟨rfl, rfl⟩
  · by_cases hx : x ∈ P
    · have hrev : ∀ y ∈ Q, ∀ z ∈ P, D ≤ σ (y - z) := by
        intro y hy z hz
        refine (hsep z hz y hy).trans_eq ?_
        simpa only [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] using
          hσ.2.2.1 (-1) (y - z)
      rw [add_comm]
      exact gap_outside hσ hq hp hd hrev (separated_not_mem hσ hd hsep hx)
    · exact gap_outside hσ hp hq hd hsep hx
  · rw [sd_compl, add_neg_cancel]

theorem signedDistanceGapCompl (hσ : NormData σ) (hp : ProperPhase P) (he : ProperPhase E)
    (hD : (0 < D ∧ ∀ x ∈ P, ∀ y ∈ Eᶜ, D ≤ σ (x - y)) ∨ (D = 0 ∧ P = E)) (x : X N) :
    sd σ E x + D ≤ sd σ P x := by
  have hec : ProperPhase Eᶜ := ⟨he.2, by rw [compl_compl]; exact he.1⟩
  have h : D ≤ sd σ P x + sd σ Eᶜ x := by
    refine signedDistanceGap hσ hp hec (hD.imp_right ?_) x
    rintro ⟨hzero, rfl⟩
    exact ⟨hzero, rfl⟩
  rw [sd_compl, ← sub_eq_add_neg, le_sub_iff_add_le'] at h
  exact h

end BCF
end
end

/- BrownianCrystallineFlow.Resolvent -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

variable {φ F L u v : Field N} {J : Solver N} {h : ℝ}

theorem existsSolver (h₁ : CMNP.existsLip φ) : ∃ J, IsSolver φ J := by
  classical
  have hex (t : ℝ) (G : Field N) :
      ∃ v, 0 < t → Lip G → Resolves φ t G v := by
    by_cases h : 0 < t ∧ Lip G
    · obtain ⟨v, hv⟩ := h₁ t h.1 G h.2
      exact ⟨v, fun _ _ => hv⟩
    · exact ⟨G, fun ht hG => (h ⟨ht,hG⟩).elim⟩
  exact ⟨fun t G => (hex t G).choose, fun t ht G hG => (hex t G).choose_spec ht hG⟩

theorem Lip.continuous (hf : Lip F) : Continuous F := by
  obtain ⟨_, h⟩ := hf
  exact h.continuous

theorem Lip.localData (hf : Lip F) : LocalData F := by
  refine ⟨hf.continuous.measurable.aemeasurable, fun K hK => ?_⟩
  obtain ⟨b, hb⟩ := hK.bddAbove_image hf.continuous.abs.continuousOn
  exact ⟨b, (ae_restrict_mem hK.measurableSet).mono fun x hx => hb (mem_image_of_mem _ hx)⟩

theorem Lip.plus (hf : Lip F) (c : ℝ) : Lip (fun x => F x + c) := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨1*k, (isometry_add_right c).lipschitzWith.comp hk⟩

theorem Lip.shift (hf : Lip F) (a : X N) : Lip (fun x => F (x+a)) := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k*1, hk.comp (isometry_add_right a).lipschitzWith⟩

theorem Resolves.compare (hu : Resolves φ h F u) (hv : Resolves φ h L v)
    (h₂ : CMNP.compare φ) (hh : 0 < h) (hf : LocalData F) (hl : LocalData L)
    (he : ∀ᵐ x ∂volume, F x ≤ L x) : ∀ x, u x ≤ v x := by
  have hd := Measure.dense_of_ae (h₂ h hh F L u v hf hl hu hv he)
  exact fun x => closure_minimal (Subset.refl _) (isClosed_le hu.1.continuous hv.1.continuous) (hd x)

theorem Resolves.unique (hu : Resolves φ h F u) (hv : Resolves φ h F v)
    (h₂ : CMNP.compare φ) (hh : 0 < h) (hf : LocalData F) : u = v := by
  have he : ∀ᵐ x ∂volume, F x ≤ F x := Eventually.of_forall fun _ => le_rfl
  exact funext fun x => le_antisymm (hu.compare hv h₂ hh hf hf he x)
    (hv.compare hu h₂ hh hf hf he x)

theorem Resolves.plus (hu : Resolves φ h F u) (c : ℝ) :
    Resolves φ h (fun x => F x + c) (fun x => u x + c) := by
  obtain ⟨hl, z, hz, hs, hw⟩ := hu
  refine ⟨hl.plus c, z, hz, ?_, ?_⟩
  · simpa only [gradient, fderiv_add_const] using hs
  · intro η hη hc
    simpa only [add_sub_add_right_eq_sub] using hw η hη hc

theorem Resolves.neg (hu : Resolves φ h F u) (hφ : NormData φ) :
    Resolves φ h (-F) (-u) := by
  obtain ⟨⟨k, hk⟩, z, hz, hs, hw⟩ := hu
  have hn (x : X N) : φ (-x) = φ x := by simpa using hφ.2.2.1 (-1) x
  have hp (y : X N) : polar φ (-y) = polar φ y := by
    unfold polar
    congr 1
    ext r
    simp only [mem_ofPred_eq, inner_neg_right]
    constructor
    · rintro ⟨p, h, rfl⟩
      exact ⟨-p, (hn p).trans_le h, (inner_neg_left p y).symm⟩
    · rintro ⟨p, h, rfl⟩
      exact ⟨-p, (hn p).trans_le h, by rw [inner_neg_left, neg_neg]⟩
  refine ⟨⟨k, hk.neg⟩, -z, hz.neg, ?_, ?_⟩
  · have hg (x : X N) : gradient (-u) x = -gradient u x := by
      simp only [gradient, fderiv_neg, map_neg]
    simpa only [Pi.neg_apply, hp, hg, inner_neg_left, inner_neg_right, neg_neg, hn] using hs
  · intro η hη hc
    rw [← neg_zero, ← hw η hη hc, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.neg_apply, inner_neg_left]
    ring

private theorem gradient_shift (f : Field N) (b x : X N) :
    gradient (fun y => f (y+b)) x = gradient f (x+b) := by
  have chain {g : Field N} {y d : X N} {L : X N →L[ℝ] ℝ}
      (H : HasFDerivAt g L (y+d)) :
      HasFDerivAt (fun w => g (w+d)) L y :=
    H.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).add_const d)
  unfold gradient
  by_cases h : DifferentiableAt ℝ f (x+b)
  · rw [(chain h.hasFDerivAt).fderiv]
  · have h' : ¬DifferentiableAt ℝ (fun y => f (y+b)) x := by
      intro hd
      have hback := chain (g := fun w => f (w+b)) (y := x+b) (d := -b)
        (L := fderiv ℝ (fun w => f (w+b)) x) (by simpa using hd.hasFDerivAt)
      exact h (by simpa using hback.differentiableAt)
    rw [fderiv_zero_of_not_differentiableAt h', fderiv_zero_of_not_differentiableAt h]

theorem Resolves.shift (hu : Resolves φ h F u) (a : X N) :
    Resolves φ h (fun x => F (x+a)) (fun x => u (x+a)) := by
  obtain ⟨hl, z, hz, hs, hw⟩ := hu
  have hq := (measurePreserving_add_right volume a).quasiMeasurePreserving
  refine ⟨hl.shift a, fun x => z (x+a), hz.comp_quasiMeasurePreserving hq, ?_, ?_⟩
  · simp only [gradient_shift]
    have hsa := hq.ae hs
    exact hsa
  · intro η hη hc
    have hi := hw (fun y => η (y + -a))
      (hη.comp (contDiff_id.add contDiff_const)) (hc.comp_homeomorph (Homeomorph.addRight (-a)))
    rw [← integral_add_right_eq_self _ a] at hi
    simpa only [gradient_shift, add_neg_cancel_right] using hi

theorem IsSolver.mono (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hh : 0 < h)
    (hf : Lip F) (hl : Lip L) (he : ∀ x, F x ≤ L x) : ∀ x, J h F x ≤ J h L x := by
  exact (hj h hh F hf).compare (hj h hh L hl) h₂ hh hf.localData hl.localData
    (Eventually.of_forall he)

theorem IsSolver.plus (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hh : 0 < h)
    (hf : Lip F) (c : ℝ) : J h (fun x => F x + c) = fun x => J h F x + c := by
  exact (hj h hh _ (hf.plus c)).unique ((hj h hh F hf).plus c) h₂ hh (hf.plus c).localData

theorem IsSolver.neg (hj : IsSolver φ J) (hφ : NormData φ) (h₂ : CMNP.compare φ)
    (hh : 0 < h) (hf : Lip F) : J h (-F) = -(J h F) := by
  have hn : Lip (-F) := by
    obtain ⟨k, hk⟩ := hf
    exact ⟨k, hk.neg⟩
  exact (hj h hh _ hn).unique ((hj h hh F hf).neg hφ) h₂ hh hn.localData

theorem IsSolver.shift (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hh : 0 < h)
    (hf : Lip F) (a : X N) : J h (fun x => F (x+a)) = fun x => J h F (x+a) := by
  exact (hj h hh _ (hf.shift a)).unique ((hj h hh F hf).shift a) h₂ hh (hf.shift a).localData

theorem resolverLaws (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hh : 0 < h)
    (hf : Lip F) {σ : Field N} (hσ : NormData σ) {K : ℝ}
    (hk : ∀ x y, |F x - F y| ≤ K * σ (x-y)) :
    ∀ x y, |J h F x - J h F y| ≤ K * σ (x-y) := by
  have bound (x y : X N) : J h F x - J h F y ≤ K * σ (x-y) := by
    have le (z : X N) : F (z+(x-y)) ≤ F z + K * σ (x-y) := by
      have hh' := le_of_abs_le (hk (z+(x-y)) z)
      rw [add_sub_cancel_left] at hh'
      exact (sub_le_iff_le_add'.mp hh')
    have q := hj.mono h₂ hh (hf.shift (x-y)) (hf.plus _) le y
    simp only [hj.shift h₂ hh hf, hj.plus h₂ hh hf, add_sub_cancel] at q
    exact sub_le_iff_le_add'.mpr q
  intro x y
  have he : σ (y-x) = σ (x-y) := by
    simpa only [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] using hσ.2.2.1 (-1) (x-y)
  exact abs_le'.mpr ⟨bound x y, by rw [neg_sub, ← he]; exact bound y x⟩

end BCF
end
end

/- BrownianCrystallineFlow.Choices -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

def Steps (σ : Field N) (J : Solver N) (g : Force N) (w : Signal)
    (h : ℝ) (P : ℕ → Set (X N)) : Prop :=
  ∀ j, (¬ProperPhase (P j) → P (j+1) = P j) ∧
    (ProperPhase (P j) →
      {x | update σ J g w h j (P j) x < 0} ⊆ P (j+1) ∧
      P (j+1) ⊆ {x | update σ J g w h j (P j) x ≤ 0})

def FreeChoice (σ : Field N) (J : Solver N) (g : Force N) (f : Field N)
    (w : Signal) (h : ℝ) (P : ℕ → Set (X N)) : Prop :=
  ({x | f x < 0} ⊆ P 0 ∧ P 0 ⊆ {x | f x ≤ 0}) ∧
    (∀ j, NullMeasurableSet (P j) volume) ∧ Steps σ J g w h P

variable {σ f : Field N} {J : Solver N} {g : Force N} {w : Signal}
    {h : ℝ} {P Q : ℕ → Set (X N)}

theorem Allowed.freeChoice (hP : Allowed σ J g f w h P) :
    FreeChoice σ J g f w h P := by
  refine ⟨?_, hP.2⟩
  rw [hP.1]
  exact ⟨fun _ hx => (show f _ < 0 from hx).le, Subset.refl _⟩

theorem FreeChoice.complement (hP : FreeChoice σ J g f w h P)
    (hneg : ∀ j, ProperPhase (P j) → ∀ x,
      update σ J (-g) (-w) h j (P j)ᶜ x = -update σ J g w h j (P j) x) :
    FreeChoice σ J (-g) (-f) (-w) h (fun j => (P j)ᶜ) := by
  refine ⟨⟨?_, ?_⟩, fun j => (hP.2.1 j).compl, fun j => ?_⟩
  · intro x hx hin
    change -f x < 0 at hx
    exact (neg_lt_zero.mp hx).not_ge (hP.1.2 hin)
  · intro x hx
    change -f x ≤ 0
    exact neg_nonpos.mpr (le_of_not_gt fun h => hx (hP.1.1 h))
  · have hc : ProperPhase (P j)ᶜ ↔ ProperPhase (P j) := by
      simp only [ProperPhase, compl_compl, and_comm]
    constructor
    · intro hn
      exact congrArg (fun A : Set (X N) => Aᶜ) ((hP.2.2 j).1 (mt hc.mpr hn))
    · intro hp
      have hh := hc.mp hp
      obtain ⟨ha,hb⟩ := (hP.2.2 j).2 hh
      constructor
      · intro x hx hin
        change update σ J (-g) (-w) h j (P j)ᶜ x < 0 at hx
        rw [hneg j hh x] at hx
        exact (neg_lt_zero.mp hx).not_ge (hb hin)
      · intro x hx
        change update σ J (-g) (-w) h j (P j)ᶜ x ≤ 0
        rw [hneg j hh x]
        exact neg_nonpos.mpr (le_of_not_gt fun h => hx (ha h))

theorem closedSteps (l : ℝ) : Steps σ J g w h (closedPhase σ J g f w h l) := by
  intro j
  have hs : closedPhase σ J g f w h l (j+1) =
      closedStep σ J g w h j (closedPhase σ J g f w h l j) := rfl
  rw [hs]
  constructor
  · intro hn
    rw [closedStep, ite_eq_right hn]
  · intro hp
    rw [closedStep, ite_eq_left hp]
    exact ⟨fun x hx => (show update σ J g w h j (closedPhase σ J g f w h l j) x < 0 from hx).le, Subset.refl _⟩

def Spaced (σ : Field N) (A B : Set (X N)) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ x ∈ A, ∀ y ∈ Bᶜ, D ≤ σ (x-y)

theorem Spaced.subset {A B : Set (X N)} (hgap : Spaced σ A B) (hσ : NormData σ) :
    A ⊆ B := by
  obtain ⟨D,hD,he⟩ := hgap
  intro x hx
  by_contra hn
  exact hD.not_ge ((he x hx x hn).trans_eq ((hσ.2.1 _).mpr (sub_self x)))

theorem Steps.spaced (hP : Steps σ J g w h P) (hQ : Steps σ J g w h Q)
    (hσ : NormData σ) (h0 : Spaced σ (P 0) (Q 0))
    (hstep : ∀ j, ProperPhase (P j) → ProperPhase (Q j) → Spaced σ (P j) (Q j) →
      Spaced σ {x | update σ J g w h j (P j) x ≤ 0}
        {x | update σ J g w h j (Q j) x < 0}) :
    ∀ j, Spaced σ (P j) (Q j) := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    by_cases hn : (P (j+1)).Nonempty
    · by_cases hm : (Q (j+1))ᶜ.Nonempty
      · have hp : (P j).Nonempty := by
          by_contra he
          rw [(hP j).1 (fun h => he h.1)] at hn
          exact he hn
        have hq : (Q j)ᶜ.Nonempty := by
          by_contra he
          rw [(hQ j).1 (fun h => he h.2)] at hm
          exact he hm
        have hs := ih.subset hσ
        have hpr : ProperPhase (P j) := ⟨hp, hq.mono (compl_subset_compl.mpr hs)⟩
        have hqr : ProperPhase (Q j) := ⟨hp.mono hs, hq⟩
        obtain ⟨D,hd,hsep⟩ := hstep j hpr hqr ih
        exact ⟨D, hd, fun x hx y hy => hsep x (((hP j).2 hpr).2 hx) y
          (fun h => hy (((hQ j).2 hqr).1 h))⟩
      · exact ⟨1, one_pos, fun _ _ y hy => (hm ⟨y,hy⟩).elim⟩
    · exact ⟨1, one_pos, fun x hx => (hn ⟨x,hx⟩).elim⟩

end BCF
end
end

/- BrownianCrystallineFlow.Cells -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

variable {σ : Field N} {g : Force N} {G M T : ℝ}

theorem integrableSections (hσ : Continuous σ) (hz : σ 0 = 0) (hg : Joint g)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t) (x : X N) :
    IntegrableOn (g x) (Icc 0 T) volume := by
  unfold Joint at hg
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hg
  have hgood : ∀ᵐ y ∂volume, AEStronglyMeasurable (g y) (volume.restrict (Ici 0)) :=
    hg.aestronglyMeasurable.prodMk_left
  obtain ⟨u, hu, hx⟩ := mem_closure_iff_seq_limit.mp (Measure.dense_of_ae hgood x)
  have hm (n : ℕ) : AEStronglyMeasurable (g (u n)) (volume.restrict (Icc 0 T)) :=
    AEStronglyMeasurable.mono_measure (hu n) (Measure.restrict_mono_set _ Icc_subset_Ici_self)
  refine Integrable.of_bound
    (aestronglyMeasurable_of_tendsto_ae atTop (f := fun n => g (u n)) hm ?_) G ?_
  · refine hb.mono fun t ht => tendsto_iff_dist_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun n => M * σ (u n - x)) atTop (𝓝 0) := by
      simpa only [sub_self, hz, mul_zero, Function.comp_apply] using
        ((hσ.tendsto (x - x)).comp (hx.sub tendsto_const_nhds)).const_mul M
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim
    rw [Real.dist_eq]
    exact ht.2 (u n) x
  · refine hb.mono fun t ht => ?_
    rw [Real.norm_eq_abs]
    exact ht.1 x

theorem cellBounds (hσ : Continuous σ) (hz : σ 0 = 0) (hg : Joint g)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    (∀ x, IntervalIntegrable (g x) volume a b) ∧
    (∀ x, |∫ s in a..b, g x s| ≤ G * (b-a)) ∧
    ∀ x y, |(∫ s in a..b, g x s) - ∫ s in a..b, g y s| ≤
      M * (b-a) * σ (x-y) := by
  have hsub : Ioc a b ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hbT)
  have hi (x : X N) : IntervalIntegrable (g x) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      ((integrableSections hσ hz hg hb x).mono_set hsub)
  have estimate {f : ℝ → ℝ} {C : ℝ} (hf : ∀ t, Bounds σ g G M t → |f t| ≤ C) :
      |∫ s in a..b, f s| ≤ C * (b-a) := by
    have hu : ∀ᵐ t ∂volume, t ∈ uIoc a b → ‖f t‖ ≤ C := by
      rw [uIoc_of_le hab]
      refine ((ae_restrict_iff' measurableSet_Icc).1 hb).mono fun t ht htm => ?_
      rw [Real.norm_eq_abs]
      exact hf t (ht (hsub htm))
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const_ae hu
  refine ⟨hi, fun x => estimate fun _ ht => ht.1 x, fun x y => ?_⟩
  rw [← intervalIntegral.integral_sub (hi x) (hi y), mul_right_comm M]
  exact estimate fun _ ht => ht.2 x y

end BCF
end
end

/- BrownianCrystallineFlow.Scheme -/
section
open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

def updateData (σ : Field N) (g : Force N) (h : ℝ) (j : ℕ) (P : Set (X N)) (x : X N) : ℝ :=
  sd σ P x + ∫ s in (j : ℝ) * h..((j : ℝ) + 1) * h, g x s

open Classical in
def strictStep (σ : Field N) (J : Solver N) (g : Force N) (w : Signal)
    (h : ℝ) (j : ℕ) (P : Set (X N)) : Set (X N) :=
  if ProperPhase P then {x | update σ J g w h j P x < 0} else P

def strictPhase (σ : Field N) (J : Solver N) (g : Force N) (f : Field N) (w : Signal)
    (h l : ℝ) : ℕ → Set (X N) :=
  Nat.rec {x | f x ≤ l} (strictStep σ J g w h)

variable {σ φ f : Field N} {J : Solver N} {g : Force N}
  {G M T h l l' : ℝ} {j : ℕ} {P Q : Set (X N)}

theorem update_eq (σ : Field N) (J : Solver N) (g : Force N) (w : Signal)
    (h : ℝ) (j : ℕ) (P : Set (X N)) (x : X N) :
    update σ J g w h j P x = J h (updateData σ g h j P) x +
      (w (((j : ℝ) + 1) * h).toNNReal - w ((j : ℝ) * h).toNNReal) := by
  rfl

theorem NormData.lip_of_bound (hσ : NormData σ) {K : ℝ} (hk : 0 ≤ K)
    (hb : ∀ x y, |f x - f y| ≤ K * σ (x - y)) : Lip f := by
  obtain ⟨_, C, _, hC, hbound⟩ := hσ.equiv
  refine ⟨⟨K * C, mul_nonneg hk hC.le⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  change |f x - f y| ≤ K * C * ‖x - y‖
  rw [mul_assoc]
  exact (hb x y).trans (mul_le_mul_of_nonneg_left (hbound (x - y)).2 hk)

theorem sd_lip (hσ : NormData σ) (hp : ProperPhase P) : Lip (sd σ P) := by
  apply hσ.lip_of_bound (K := 1) zero_le_one
  intro x y
  rw [one_mul]
  exact sd_lipschitz hσ hσ.continuous hp x y

theorem updateDataBounds (hσ : NormData σ) (hg : Joint g)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hh : 0 < h) (hj : ((j : ℝ) + 1) * h ≤ T) (hp : ProperPhase P) :
    (∀ x, IntervalIntegrable (g x) volume ((j : ℝ) * h) (((j : ℝ) + 1) * h)) ∧
    (∀ x, |updateData σ g h j P x - sd σ P x| ≤ G * h) ∧
    ∀ x y, |updateData σ g h j P x - updateData σ g h j P y| ≤
      (1 + M * h) * σ (x - y) := by
  have ha : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh.le
  have hab : (j : ℝ) * h ≤ ((j : ℝ) + 1) * h :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh.le
  have hlen : ((j : ℝ) + 1) * h - (j : ℝ) * h = h := by
    rw [add_mul, one_mul, add_sub_cancel_left]
  obtain ⟨hi, hsize, hdiff⟩ :=
    cellBounds hσ.continuous ((hσ.2.1 0).mpr rfl) hg hb ha hab hj
  rw [hlen] at hsize hdiff
  refine ⟨hi, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [updateData, add_sub_cancel_left]
    exact hsize x
  · rw [updateData, updateData, add_sub_add_comm, add_mul (1 : ℝ) (M * h), one_mul]
    exact (abs_add_le _ _).trans
      (add_le_add (sd_lipschitz hσ hσ.continuous hp x y) (hdiff x y))

theorem LocalForce.updateDataBounds (hg : LocalForce σ g) (hσ : NormData σ)
    (hh : 0 < h) (j : ℕ) :
    ∃ G M : ℝ, 0 ≤ G ∧ 0 ≤ M ∧ ∀ P, ProperPhase P →
      (∀ x, |updateData σ g h j P x - sd σ P x| ≤ G * h) ∧
      ∀ x y, |updateData σ g h j P x - updateData σ g h j P y| ≤
        (1 + M * h) * σ (x - y) := by
  have hj : 0 < ((j : ℝ) + 1) * h :=
    mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) zero_lt_one) hh
  obtain ⟨G, M, hG, hM, hb⟩ := hg.2 _ hj
  exact ⟨G, M, hG, hM, fun _ hp ↦ (BCF.updateDataBounds (j := j) hσ hg.1 hb hh le_rfl hp).2⟩

theorem updateData_lip (hσ : NormData σ) (hg : LocalForce σ g) (hh : 0 < h)
    (j : ℕ) (hp : ProperPhase P) : Lip (updateData σ g h j P) := by
  obtain ⟨_, M, _, hM, hb⟩ := hg.updateDataBounds hσ hh j
  exact hσ.lip_of_bound (add_nonneg zero_le_one (mul_nonneg hM hh.le)) (hb P hp).2

theorem update_lip (hσ : NormData σ) (hg : LocalForce σ g) (hJ : IsSolver φ J)
    (w : Signal) (hh : 0 < h) (j : ℕ) (hp : ProperPhase P) :
    Lip (update σ J g w h j P) := by
  have hf := updateData_lip hσ hg hh j hp
  exact (hJ h hh _ hf).1.plus (w (((j : ℝ) + 1) * h).toNNReal - w ((j : ℝ) * h).toNNReal)

theorem update_continuous (hσ : NormData σ) (hg : LocalForce σ g) (hJ : IsSolver φ J)
    (w : Signal) (hh : 0 < h) (j : ℕ) (hp : ProperPhase P) :
    Continuous (update σ J g w h j P) := by
  exact (update_lip hσ hg hJ w hh j hp).continuous

theorem update_lipschitz (hσ : NormData σ) (hg : Joint g)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hM : 0 ≤ M) (hJ : IsSolver φ J) (h₂ : CMNP.compare φ) (w : Signal)
    (hh : 0 < h) (hj : ((j : ℝ) + 1) * h ≤ T) (hp : ProperPhase P) :
    ∀ x y, |update σ J g w h j P x - update σ J g w h j P y| ≤
      (1 + M * h) * σ (x - y) := by
  have hb' := (updateDataBounds hσ hg hb hh hj hp).2.2
  have hf := hσ.lip_of_bound (add_nonneg zero_le_one (mul_nonneg hM hh.le)) hb'
  intro x y
  rw [update_eq, update_eq, add_sub_add_right_eq_sub]
  exact resolverLaws hJ h₂ hh hf hσ hb' x y

theorem update_anti (hσ : NormData σ) (hg : LocalForce σ g) (hJ : IsSolver φ J)
    (h₂ : CMNP.compare φ) (w : Signal) (hh : 0 < h) (j : ℕ)
    (hp : ProperPhase P) (hq : ProperPhase Q) (hPQ : P ⊆ Q) :
    ∀ x, update σ J g w h j Q x ≤ update σ J g w h j P x := by
  have hle : ∀ x, updateData σ g h j Q x ≤ updateData σ g h j P x :=
    fun x ↦ add_le_add_left (sd_anti σ hp hq hPQ x) _
  have hJle := hJ.mono h₂ hh (updateData_lip hσ hg hh j hq) (updateData_lip hσ hg hh j hp) hle
  exact fun x ↦ add_le_add_left (hJle x) _

theorem stationarySteps (σ : Field N) (J : Solver N) (g : Force N) (w : Signal)
    (h : ℝ) (j : ℕ) (hp : ¬ ProperPhase P) :
    closedStep σ J g w h j P = P ∧ strictStep σ J g w h j P = P := by
  exact ⟨ite_eq_right hp, ite_eq_right hp⟩

private theorem steps_mono (hσ : NormData σ) (hg : LocalForce σ g) (hJ : IsSolver φ J)
    (h₂ : CMNP.compare φ) (w : Signal) (hh : 0 < h) (j : ℕ) (hPQ : P ⊆ Q) :
    closedStep σ J g w h j P ⊆ closedStep σ J g w h j Q ∧
    strictStep σ J g w h j P ⊆ strictStep σ J g w h j Q := by
  obtain rfl | hp := P.eq_empty_or_nonempty
  · have hs := stationarySteps σ J g w h j (P := ∅) (by simp [ProperPhase])
    rw [hs.1, hs.2]
    exact ⟨empty_subset _, empty_subset _⟩
  by_cases hq : Q = univ
  · subst Q
    have hs := stationarySteps σ J g w h j (P := univ) (by simp [ProperPhase])
    rw [hs.1, hs.2]
    exact ⟨subset_univ _, subset_univ _⟩
  have hqc := nonempty_compl.mpr hq
  have hp' : ProperPhase P := ⟨hp, hqc.mono (compl_subset_compl_of_subset hPQ)⟩
  have hq' : ProperPhase Q := ⟨hp.mono hPQ, hqc⟩
  have hu := update_anti hσ hg hJ h₂ w hh j hp' hq' hPQ
  simp only [closedStep, strictStep, ite_eq_left hp', ite_eq_left hq']
  exact ⟨fun x hx ↦ (hu x).trans hx, fun x hx ↦ lt_of_le_of_lt (hu x) hx⟩

theorem closedStep_mono (hσ : NormData σ) (hg : LocalForce σ g) (hJ : IsSolver φ J)
    (h₂ : CMNP.compare φ) (w : Signal) (hh : 0 < h) (j : ℕ) (hPQ : P ⊆ Q) :
    closedStep σ J g w h j P ⊆ closedStep σ J g w h j Q := by
  exact (steps_mono hσ hg hJ h₂ w hh j hPQ).1

theorem strictStep_mono (hσ : NormData σ) (hg : LocalForce σ g) (hJ : IsSolver φ J)
    (h₂ : CMNP.compare φ) (w : Signal) (hh : 0 < h) (j : ℕ) (hPQ : P ⊆ Q) :
    strictStep σ J g w h j P ⊆ strictStep σ J g w h j Q := by
  exact (steps_mono hσ hg hJ h₂ w hh j hPQ).2

theorem closedPhase_zero (σ : Field N) (J : Solver N) (g : Force N) (f : Field N)
    (w : Signal) (h l : ℝ) : closedPhase σ J g f w h l 0 = {x | f x ≤ l} := by
  rfl

theorem closedPhase_succ (σ : Field N) (J : Solver N) (g : Force N) (f : Field N)
    (w : Signal) (h l : ℝ) (j : ℕ) :
    closedPhase σ J g f w h l (j + 1) =
      closedStep σ J g w h j (closedPhase σ J g f w h l j) := by
  rfl

theorem strictPhase_zero (σ : Field N) (J : Solver N) (g : Force N) (f : Field N)
    (w : Signal) (h l : ℝ) : strictPhase σ J g f w h l 0 = {x | f x ≤ l} := by
  rfl

theorem strictPhase_succ (σ : Field N) (J : Solver N) (g : Force N) (f : Field N)
    (w : Signal) (h l : ℝ) (j : ℕ) :
    strictPhase σ J g f w h l (j + 1) =
      strictStep σ J g w h j (strictPhase σ J g f w h l j) := by
  rfl

theorem phaseOrder (hσ : NormData σ) (hg : LocalForce σ g) (hJ : IsSolver φ J)
    (h₂ : CMNP.compare φ) (f : Field N) (w : Signal) (hh : 0 < h) (hl : l ≤ l') (j : ℕ) :
    closedPhase σ J g f w h l j ⊆ closedPhase σ J g f w h l' j := by
  induction j with
  | zero =>
    rw [closedPhase_zero, closedPhase_zero]
    exact fun _ hx ↦ le_trans hx hl
  | succ j ih =>
    rw [closedPhase_succ, closedPhase_succ]
    exact closedStep_mono hσ hg hJ h₂ w hh j ih

private theorem allowed_of_steps (hσ : NormData σ) (hg : LocalForce σ g) (hJ : IsSolver φ J)
    (hf : Continuous f) (w : Signal) (hh : 0 < h) {A : ℕ → Set (X N)}
    (h₀ : A 0 = {x | f x ≤ 0})
    (hs : ∀ j, A (j + 1) = closedStep σ J g w h j (A j) ∨
      A (j + 1) = strictStep σ J g w h j (A j)) : Allowed σ J g f w h A := by
  have hstat (j : ℕ) (hp : ¬ ProperPhase (A j)) : A (j + 1) = A j := by
    obtain ⟨hc, ht⟩ := stationarySteps σ J g w h j hp
    exact (hs j).elim (fun e ↦ e.trans hc) (fun e ↦ e.trans ht)
  have hlevel (j : ℕ) (hp : ProperPhase (A j)) :
      A (j + 1) = {x | update σ J g w h j (A j) x ≤ 0} ∨
      A (j + 1) = {x | update σ J g w h j (A j) x < 0} := by
    simpa only [closedStep, strictStep, ite_eq_left hp] using hs j
  refine ⟨h₀, ?_, fun j ↦ ⟨hstat j, fun hp ↦ ?_⟩⟩
  · intro j
    induction j with
    | zero =>
      rw [h₀]
      exact (isClosed_le hf continuous_const).measurableSet.nullMeasurableSet
    | succ j ih =>
      by_cases hp : ProperPhase (A j)
      · have hu := update_continuous hσ hg hJ w hh j hp
        obtain hc | ht := hlevel j hp
        · rw [hc]
          exact (isClosed_le hu continuous_const).measurableSet.nullMeasurableSet
        · rw [ht]
          exact (isOpen_lt hu continuous_const).measurableSet.nullMeasurableSet
      · rw [hstat j hp]
        exact ih
  · have hsub : {x | update σ J g w h j (A j) x < 0} ⊆
        {x | update σ J g w h j (A j) x ≤ 0} := by
      intro x hx
      exact (show update σ J g w h j (A j) x < 0 from hx).le
    obtain hc | ht := hlevel j hp
    · rw [hc]
      exact ⟨hsub, Subset.refl _⟩
    · rw [ht]
      exact ⟨Subset.refl _, hsub⟩

theorem allowedEndpoints (hσ : NormData σ) (hg : LocalForce σ g) (hJ : IsSolver φ J)
    (hf : Continuous f) (w : Signal) (hh : 0 < h) :
    Allowed σ J g f w h (closedPhase σ J g f w h 0) ∧
    Allowed σ J g f w h (strictPhase σ J g f w h 0) := by
  constructor
  · exact allowed_of_steps hσ hg hJ hf w hh rfl (fun _ ↦ Or.inl rfl)
  · exact allowed_of_steps hσ hg hJ hf w hh rfl (fun _ ↦ Or.inr rfl)

theorem updateData_compl (σ : Field N) (g : Force N) (h : ℝ) (j : ℕ) (P : Set (X N)) :
    updateData σ (-g) h j Pᶜ = -updateData σ g h j P := by
  funext x
  simp only [updateData, Pi.neg_apply, sd_compl, intervalIntegral.integral_neg, neg_add]

theorem update_compl (hσ : NormData σ) (hφ : NormData φ) (hg : LocalForce σ g)
    (hJ : IsSolver φ J) (h₂ : CMNP.compare φ) (w : Signal)
    (hh : 0 < h) (j : ℕ) (hp : ProperPhase P) (x : X N) :
    update σ J (-g) (-w) h j Pᶜ x = -update σ J g w h j P x := by
  rw [update_eq, update_eq, updateData_compl, hJ.neg hφ h₂ hh (updateData_lip hσ hg hh j hp)]
  simp only [Pi.neg_apply, neg_add, neg_sub_neg, neg_sub]

theorem closedStep_compl (hσ : NormData σ) (hφ : NormData φ) (hg : LocalForce σ g)
    (hJ : IsSolver φ J) (h₂ : CMNP.compare φ) (w : Signal)
    (hh : 0 < h) (j : ℕ) (P : Set (X N)) :
    (closedStep σ J g w h j P)ᶜ = strictStep σ J (-g) (-w) h j Pᶜ := by
  have hpc : ProperPhase Pᶜ ↔ ProperPhase P := by
    unfold ProperPhase
    rw [compl_compl, and_comm]
  by_cases hp : ProperPhase P
  · rw [closedStep, strictStep, ite_eq_left hp, ite_eq_left (hpc.mpr hp)]
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, update_compl hσ hφ hg hJ h₂ w hh j hp,
      neg_lt_zero]
  · rw [closedStep, strictStep, ite_eq_right hp, ite_eq_right (mt hpc.mp hp)]

theorem closedPhase_compl_succ (hσ : NormData σ) (hφ : NormData φ) (hg : LocalForce σ g)
    (hJ : IsSolver φ J) (h₂ : CMNP.compare φ) (f : Field N) (w : Signal)
    (hh : 0 < h) (l : ℝ) (j : ℕ) :
    (closedPhase σ J g f w h l (j + 1))ᶜ =
      strictStep σ J (-g) (-w) h j (closedPhase σ J g f w h l j)ᶜ := by
  rw [closedPhase_succ, closedStep_compl hσ hφ hg hJ h₂ w hh]

end BCF
end
end

/- BrownianCrystallineFlow.GapStep -/
section
open Set
open scoped NNReal

noncomputable section
namespace BCF
variable {N : ℕ} {σ φ F G : Field N} {J : Solver N} {P Q : Set (X N)}
    {h L D A c d : ℝ}

private theorem gap_lip (hσ : NormData σ) (hL : 0 ≤ L)
    (hF : ∀ x y, |F x - F y| ≤ L * σ (x - y)) : Lip F := by
  obtain ⟨_, C, _, hC, hbound⟩ := hσ.equiv
  refine ⟨NNReal.mk (L * C) (mul_nonneg hL hC.le), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_mk, mul_assoc]
  exact (hF x y).trans (mul_le_mul_of_nonneg_left (hbound _).2 hL)

theorem sd_add_lipschitz (hσ : NormData σ) (hp : ProperPhase P)
    (hF : ∀ x y, |F x - F y| ≤ L * σ (x - y)) :
    ∀ x y, |(sd σ P + F) x - (sd σ P + F) y| ≤ (1 + L) * σ (x - y) := by
  intro x y
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul, one_mul]
  exact (abs_add_le _ _).trans (add_le_add (sd_lipschitz hσ hσ.continuous hp x y) (hF x y))

theorem IsSolver.sum_lower_bound (hJ : IsSolver φ J) (hφ : NormData φ)
    (h₂ : CMNP.compare φ) (hh : 0 < h) (hf : Lip F) (hg : Lip G)
    (hb : ∀ z, D ≤ F z + G z) (x : X N) :
    D ≤ J h F x + J h G x := by
  have hn : Lip (-G) := by
    obtain ⟨k, hk⟩ := hg
    exact ⟨k, hk.neg⟩
  have he (z : X N) : (-G) z + D ≤ F z := by
    rw [Pi.neg_apply, neg_add_eq_sub]
    exact sub_le_iff_le_add.mpr (hb z)
  have hle := hJ.mono h₂ hh (hn.plus D) hf he x
  rw [hJ.plus h₂ hh hn D, hJ.neg hφ h₂ hh hg] at hle
  simp only [Pi.neg_apply, neg_add_eq_sub] at hle
  exact sub_le_iff_le_add.mp hle

private theorem resolver_gap (hσ : NormData σ) (hφ : NormData φ) (hJ : IsSolver φ J)
    (h₂ : CMNP.compare φ) (hh : 0 < h) (hf : Lip F) (hg : Lip G)
    (hb : ∀ z, D ≤ F z + G z) (hG : ∀ x y, |G x - G y| ≤ L * σ (x - y))
    {x y : X N} (hx : J h F x + c ≤ 0) (hy : J h G y + d ≤ 0) :
    D + c + d ≤ L * σ (x - y) := by
  have h₁ : D + c ≤ J h G x := calc
    D + c ≤ J h F x + J h G x + c :=
      add_le_add (hJ.sum_lower_bound hφ h₂ hh hf hg hb x) le_rfl
    _ = J h F x + c + J h G x := add_right_comm _ _ _
    _ ≤ 0 + J h G x := add_le_add hx le_rfl
    _ = J h G x := zero_add _
  refine (le_sub_iff_add_le.mpr ?_).trans (le_of_abs_le (resolverLaws hJ h₂ hh hg hσ hG x y))
  rw [add_assoc _ d, add_comm d]
  exact (add_le_add h₁ hy).trans_eq (add_zero _)

theorem gapStep (hσ : NormData σ) (hφ : NormData φ) (hJ : IsSolver φ J)
    (h₂ : CMNP.compare φ) (hh : 0 < h) (hL : 0 ≤ L) (hp : ProperPhase P) (hq : ProperPhase Q)
    (hD : (0 < D ∧ ∀ x ∈ P, ∀ y ∈ Q, D ≤ σ (x - y)) ∨ (D = 0 ∧ Q = Pᶜ))
    (hF : ∀ x y, |F x - F y| ≤ L * σ (x - y))
    (hG : ∀ x y, |G x - G y| ≤ L * σ (x - y)) (hFG : ∀ z, 0 ≤ F z + G z) :
    ∀ x y, J h (sd σ P + F) x + c ≤ 0 → J h (sd σ Q + G) y + d ≤ 0 →
      max (D + c + d) 0 / (1 + L) ≤ σ (x - y) := by
  intro x y hx hy
  have hk : 0 < 1 + L := add_pos_of_pos_of_nonneg zero_lt_one hL
  have hf := gap_lip hσ hk.le (sd_add_lipschitz hσ hp hF)
  have hG' := sd_add_lipschitz hσ hq hG
  have hg := gap_lip hσ hk.le hG'
  have hb (z : X N) : D ≤ (sd σ P + F) z + (sd σ Q + G) z := by
    rw [Pi.add_apply, Pi.add_apply, add_add_add_comm]
    exact (add_zero D).symm.trans_le (add_le_add (signedDistanceGap hσ hp hq hD z) (hFG z))
  apply (div_le_iff₀' hk).mpr
  exact max_le (resolver_gap hσ hφ hJ h₂ hh hf hg hb hG' hx hy) (mul_nonneg hk.le (hσ.1 _))

theorem ballGapStep (hσ : NormData σ) (hφ : NormData φ) (hJ : IsSolver φ J)
    (h₂ : CMNP.compare φ) (hh : 0 < h) (hL : 0 ≤ L) (hp : ProperPhase P) (hq : ProperPhase Q)
    (hD : (0 < D ∧ ∀ x ∈ P, ∀ y ∈ Q, D ≤ σ (x - y)) ∨ (D = 0 ∧ Q = Pᶜ))
    (hF : ∀ x y, |F x - F y| ≤ L * σ (x - y)) (hA : ∀ z, -A ≤ F z) :
    ∀ x y, J h (sd σ P + F) x + c ≤ 0 → J h (sd σ Q) y ≤ 0 →
      max (D + c - A) 0 ≤ σ (x - y) := by
  intro x y hx hy
  have hf := gap_lip hσ (add_nonneg zero_le_one hL) (sd_add_lipschitz hσ hp hF)
  have hG (u v : X N) : |sd σ Q u - sd σ Q v| ≤ 1 * σ (u - v) := by
    rw [one_mul]
    exact sd_lipschitz hσ hσ.continuous hq u v
  have hg := gap_lip hσ zero_le_one hG
  have hb (z : X N) : D - A ≤ (sd σ P + F) z + sd σ Q z := by
    rw [Pi.add_apply, add_right_comm, sub_eq_add_neg]
    exact add_le_add (signedDistanceGap hσ hp hq hD z) (hA z)
  have hgap := resolver_gap hσ hφ hJ h₂ hh hf hg hb hG hx (y := y) (d := 0) (by rwa [add_zero])
  rw [add_zero, sub_add_eq_add_sub, one_mul] at hgap
  exact max_le hgap (hσ.1 _)

end BCF
end
end

/- BrownianCrystallineFlow.Trapping -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

variable {φ σ f : Field N} {J : Solver N} {g : Force N} {w : Signal}
    {h : ℝ} {P : ℕ → Set (X N)}

theorem updateSpaced (hσ : NormData σ) (hφ : NormData φ) (hJ : IsSolver φ J)
    (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (w : Signal) (hh : 0 < h) (j : ℕ)
    {A B : Set (X N)} (ha : ProperPhase A) (hb : ProperPhase B) (hd : Spaced σ A B) :
    Spaced σ {x | update σ J g w h j A x ≤ 0} {x | update σ J g w h j B x < 0} := by
  obtain ⟨D, hD, hsep⟩ := hd
  let a := (j : ℝ) * h
  let b := ((j : ℝ) + 1) * h
  let F : Field N := fun x => ∫ s in a..b, g x s
  let c := w b.toNNReal - w a.toNNReal
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hab : a < b := mul_lt_mul_of_pos_right (lt_add_one _) hh
  obtain ⟨G, M, _, hM, ht⟩ := hg.2 b (ha0.trans_lt hab)
  let L := M * (b-a)
  have hL : 0 ≤ L := mul_nonneg hM (sub_nonneg.mpr hab.le)
  have hF : ∀ x y, |F x - F y| ≤ L * σ (x-y) :=
    (cellBounds hσ.continuous ((hσ.2.1 0).mpr rfl) hg.1 ht ha0 hab.le le_rfl).2.2
  have hneg : ∀ x y, |(-F) x - (-F) y| ≤ L * σ (x-y) := by
    intro x y
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm (F y)] using hF x y
  have hb' : ProperPhase Bᶜ := ⟨hb.2, by rw [compl_compl]; exact hb.1⟩
  refine ⟨D / (1 + L), div_pos hD (add_pos_of_pos_of_nonneg one_pos hL), ?_⟩
  intro x hx y hy
  have hy' : update σ J (-g) (-w) h j Bᶜ y ≤ 0 := by
    rw [update_compl hσ hφ hg hJ h₂ w hh j hb]
    exact neg_nonpos.mpr (le_of_not_gt hy)
  have hs : J h (sd σ Bᶜ + -F) y + -c ≤ 0 := by
    change J h (fun x => sd σ Bᶜ x + -(∫ s in a..b, g x s)) y + -c ≤ 0
    simpa only [update, a, b, c, Pi.neg_apply, intervalIntegral.integral_neg,
      neg_sub_neg, neg_sub] using hy'
  have step := gapStep (c := c) (d := -c) hσ hφ hJ h₂ hh hL ha hb' (Or.inl ⟨hD,hsep⟩)
    hF hneg (fun z => by simp) x y hx hs
  simpa only [add_neg_cancel_right, max_eq_left hD.le] using step

theorem FreeChoice.trapped (hP : FreeChoice σ J g f w h P)
    (hσ : NormData σ) (hφ : NormData φ) (hJ : IsSolver φ J)
    (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h)
    (hf : ∀ x y, |f x - f y| ≤ σ (x-y)) : Trapped σ J g f w h P := by
  intro j l hl
  have preserve (A B : ℕ → Set (X N)) (ha : Steps σ J g w h A) (hb : Steps σ J g w h B)
      (hd : Spaced σ (A 0) (B 0)) : A j ⊆ B j :=
    (ha.spaced hb hσ hd (fun k => updateSpaced hσ hφ hJ h₂ hg w hh k) j).subset hσ
  constructor
  · apply preserve _ _ (closedSteps (-l)) hP.2.2
    refine ⟨l, hl, fun x hx y hy => ?_⟩
    change f x ≤ -l at hx
    have hy' : 0 ≤ f y := le_of_not_gt fun h => hy (hP.1.1 h)
    exact le_trans (by linarith : l ≤ f y - f x) (abs_sub_le_iff.mp (hf x y)).2
  · apply preserve _ _ hP.2.2 (closedSteps l)
    refine ⟨l, hl, fun x hx y hy => ?_⟩
    have hx' : f x ≤ 0 := hP.1.2 hx
    have hy' : l < f y := lt_of_not_ge hy
    exact le_trans (by linarith : l ≤ f y - f x) (abs_sub_le_iff.mp (hf x y)).2

theorem Allowed.trapped {E : Set (X N)} (hP : Allowed σ J g (sd σ E) w h P)
    (hσ : NormData σ) (hφ : NormData φ) (hJ : IsSolver φ J)
    (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h)
    (he : ProperPhase E) : Trapped σ J g (sd σ E) w h P := by
  exact hP.freeChoice.trapped hσ hφ hJ h₂ hg hh (sd_lipschitz hσ hσ.continuous he)

theorem freeChoiceLimits {u : Y N → ℝ} (hσ : NormData σ) (hφ : NormData φ)
    (hJ : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g)
    (hf : ∀ x y, |f x - f y| ≤ σ (x-y)) (hu : Continuous u) (hc : Closures u)
    (hm : MeshStability σ J g f w u)
    (hfin : ∀ v, GoodPath v → ∀ h : ℝ, 0 < h → ∀ p,
      (levels σ J g f v h p).Nonempty ∧ BddBelow (levels σ J g f v h p))
    (a : ℕ → ℝ) (v : ℕ → Signal) (Q : ℕ → ℕ → Set (X N))
    (ha : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0)) (hv : ∀ n, GoodPath (v n))
    (hvw : TendstoLocallyUniformly v w atTop)
    (hQ : ∀ n, FreeChoice σ J g f (v n) (a n) (Q n)) :
    TauCeti.IsKuratowskiLimit atTop (Tracks a Q) {p | u p ≤ 0} ∧
    TauCeti.IsKuratowskiLimit atTop (fun n => (Tracks a Q n)ᶜ) {p | 0 ≤ u p} := by
  let V := fun n p => sInf (levels σ J g f (v n) (a n) p)
  have ht : TendstoLocallyUniformly V u atTop := hm a v ha ha0 hv hvw
  have hb (n : ℕ) (p : Y N) :
      (V n p < 0 → p ∈ Tracks a Q n) ∧ (p ∈ Tracks a Q n → V n p ≤ 0) := by
    obtain ⟨hne, hb⟩ := hfin _ (hv n) _ (ha n) p
    exact allowedSigns ((hQ n).trapped hσ hφ hJ h₂ hg (ha n) hf) p hne hb
  refine ⟨CrystallinePilot.phase_kuratowski_limit hu ht
    (fun n p => (hb n p).1) (fun n p => (hb n p).2) hc.1, ?_⟩
  have hn : TendstoLocallyUniformly (fun n p => -V n p) (-u) atTop := by
    simpa only [Metric.tendstoLocallyUniformly_iff, Pi.neg_apply, dist_neg_neg] using ht
  have hc' : closure {p | (-u) p < 0} = {p | (-u) p ≤ 0} := by
    simpa only [Pi.neg_apply, neg_lt_zero, neg_nonpos] using hc.2
  have hk := CrystallinePilot.phase_kuratowski_limit (A := fun n => (Tracks a Q n)ᶜ)
    hu.neg hn (fun n p hneg hin => (neg_lt_zero.mp hneg).not_ge ((hb n p).2 hin))
      (fun n p hnot => neg_nonpos.mpr (le_of_not_gt fun hlt => hnot ((hb n p).1 hlt))) hc'
  simpa only [Pi.neg_apply, neg_nonpos] using hk

end BCF
end
end

/- BrownianCrystallineFlow.Reduction -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

def FlowProperties (φ ψ : Field N) (g : Force N) (E : Set (X N))
    (J : Solver N) (S : FlowMap N) : Prop :=
  let σ := polar ψ
  let f := sd σ E
  StronglyMeasurable S ∧
  (∀ v, GoodPath v → ∀ h : ℝ, 0 < h → ∀ p,
    (levels σ J g f v h p).Nonempty ∧ BddBelow (levels σ J g f v h p)) ∧
  ∃ c : ℝ, 0 < c ∧ (∀ x, c * polar φ x ≤ σ x) ∧
    ∀ w : PathSpace, GoodPath w →
      HasLimit σ J g f w (S w) ∧ MeshStability σ J g f w (S w) ∧
      RangeBound (polar φ) g σ w c (S w)

def Deterministic11 (φ ψ : Field N) (g : Force N) (E : Set (X N)) : Prop :=
  2 ≤ N → NormData φ → NormData ψ → LocalForce (polar ψ) g → Initial (polar ψ) E →
  CMNP.compare φ → CMNP.converges φ ψ →
    ∀ J, IsSolver φ J → ∃ S, FlowProperties φ ψ g E J S

def Canonical11 (φ ψ : Field N) (g : Force N) (E : Set (X N)) (β : ℝ) : Prop :=
  2 ≤ N → NormData φ → NormData ψ → LocalForce (polar ψ) g → Initial (polar ψ) E →
  0 < β → CMNP.compare φ → ∀ J, IsSolver φ J → ∀ S, FlowProperties φ ψ g E J S →
    ∀ ν : Measure PathSpace, IsBrownianReal (fun t (w : PathSpace) => w t) ν →
      NoZeroExtrema (fun w : PathSpace => S (β • w)) ν

theorem reduce11 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℝ≥0 → Ω → ℝ) (β : ℝ) (φ ψ : Field N) (g : Force N) (E : Set (X N))
    (hd : Deterministic11 φ ψ g E) (ha : Canonical11 φ ψ g E β) :
    Goal11 μ B β φ ψ g E := by
  intro hN hφ hψ hg he hB hβ h₁ h₂ hcv
  dsimp only
  refine ⟨existsSolver h₁, fun J hJ => ?_⟩
  obtain ⟨S,hS⟩ := hd hN hφ hψ hg he h₂ hcv J hJ
  obtain ⟨W,hm,h0,_,hi,hW⟩ := wienerTransfer hB
  have hatom := ha hN hφ hψ hg he hβ h₂ J hJ S hS (μ.map W) hW
  obtain ⟨hs,hfin,c,hc,_,hpaths⟩ := hS
  let U : Ω → C(Y N, ℝ) := fun ξ => S (β • W ξ)
  have hext : NoZeroExtrema U μ := by
    intro K hk hne ht
    exact ae_of_ae_map hm.measurable.aemeasurable (hatom K hk hne ht)
  refine ⟨U, hs.comp_measurable (hm.const_smul β).measurable, ?_⟩
  apply simultaneousConsequences (μ := μ) hψ.polar_norm he hfin _ _ hext
  · intro v _ h hh P hP
    exact hP.trapped hψ.polar_norm hφ hJ h₂ hg hh he.1
  · filter_upwards [hi] with ξ hξ
    have hw : GoodPath (β • W ξ : PathSpace) := by
      refine ⟨(β • W ξ).continuous, ?_⟩
      change β * W ξ 0 = 0
      rw [h0, mul_zero]
    have eqw : (fun t => β * B t ξ) = ⇑(β • W ξ : PathSpace) :=
      funext fun t => congrArg (β * ·) (hξ t).symm
    obtain ⟨hl, hmsh, hr⟩ := hpaths _ hw
    rw [eqw]
    exact ⟨hw,hl,hmsh,signPersistence_of_range hφ.polar_norm hg hw hl.1 hN hc hr⟩

end BCF
end
end

/- BrownianCrystallineFlow.Approximation -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

def polyPath (p : Polynomial ℝ) : PathSpace :=
  ⟨fun t => p.eval (t : ℝ) - p.eval 0,
    (p.continuous.comp NNReal.continuous_coe).sub continuous_const⟩

theorem polyPath_good (p : Polynomial ℝ) : GoodPath (polyPath p) := by
  exact ⟨(polyPath p).continuous, by simp [polyPath]⟩

theorem polynomialSignals {w : Signal} (hw : GoodPath w) :
    ∃ p : ℕ → Polynomial ℝ, TendstoLocallyUniformly (fun n => ⇑(polyPath (p n))) w atTop := by
  let f : ℝ → ℝ := fun t => w t.toNNReal
  have hc : Continuous f := hw.1.comp continuous_real_toNNReal
  choose p hp using fun n : ℕ => exists_polynomial_near_of_continuousOn 0 (n : ℝ) f
    hc.continuousOn (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨p, tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K hK =>
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  obtain ⟨T, hT⟩ := hK.bddAbove_image NNReal.continuous_coe.continuousOn
  have hlarge : ∀ᶠ n : ℕ in atTop, T ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)
  filter_upwards [hlarge, tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (half_pos hε))] with n hn hnε
  intro t ht
  have ht' : (t : ℝ) ≤ n := (hT (mem_image_of_mem _ ht)).trans hn
  have h₀ := (hp n 0 ⟨le_rfl, Nat.cast_nonneg _⟩).trans hnε
  have h₁ := (hp n _ ⟨t.coe_nonneg, ht'⟩).trans hnε
  simp only [f, Real.toNNReal_coe, Real.toNNReal_zero, hw.2, sub_zero] at h₀ h₁
  rw [dist_comm, Real.dist_eq]
  change |(p n).eval (t : ℝ) - (p n).eval 0 - w t| < ε
  rw [sub_right_comm]
  exact (abs_sub _ _).trans_lt ((add_lt_add h₁ h₀).trans_eq (add_halves ε))

theorem MeshStability.approximation {σ f : Field N} {J : Solver N} {g : Force N}
    {w : Signal} {U : Y N → ℝ} (hm : MeshStability σ J g f w U)
    {v : ℕ → Signal} {V : ℕ → Y N → ℝ} (hv : ∀ n, GoodPath (v n))
    (hvw : TendstoLocallyUniformly v w atTop) (hl : ∀ n, HasLimit σ J g f (v n) (V n)) :
    TendstoLocallyUniformly V U atTop := by
  refine tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K hK =>
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let F (n : ℕ) (h : ℝ) (x : Y N) := sInf (levels σ J g f (v n) h x)
  have ex (n : ℕ) : ∃ h : ℝ, 0 < h ∧ h < 1 / ((n : ℝ) + 1) ∧
      ∀ x ∈ K, dist (V n x) (F n h x) < ε / 2 := by
    have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp (hl n).2 K hK
    have hlo : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    have hhi : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 / ((n : ℝ) + 1) :=
      (eventually_lt_nhds Nat.one_div_pos_of_nat).filter_mono nhdsWithin_le_nhds
    exact (hlo.and (hhi.and (Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hε)))).exists
  choose h hh hhi he using ex
  have ht : Tendsto h atTop (𝓝 0) :=
    squeeze_zero (fun n => (hh n).le) (fun n => (hhi n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp (hm h v hh ht hv hvw) K hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hε)] with n hn
  intro x hx
  refine (dist_triangle _ (F n (h n) x) _).trans_lt ?_
  rw [dist_comm (F n (h n) x)]
  exact (add_lt_add (hn x hx) (he n x hx)).trans_eq (add_halves ε)

theorem FlowProperties.polynomialLimit {φ ψ : Field N} {g : Force N} {E : Set (X N)}
    {J : Solver N} {S : FlowMap N} (hS : FlowProperties φ ψ g E J S)
    {w : PathSpace} (hw : GoodPath w) :
    HasLimit (polar ψ) J g (sd (polar ψ) E) w (S w) ∧
    ∃ p : ℕ → Polynomial ℝ, TendstoLocallyUniformly (fun n => ⇑(polyPath (p n))) w atTop ∧
      TendstoLocallyUniformly (fun n => ⇑(S (polyPath (p n)))) (S w) atTop := by
  obtain ⟨_,_,_,_,_,hs⟩ := hS
  obtain ⟨hlim,hm,_⟩ := hs w hw
  obtain ⟨p,hp⟩ := polynomialSignals hw
  exact ⟨hlim,p,hp,hm.approximation (fun n => polyPath_good (p n)) hp
    (fun n => (hs _ (polyPath_good (p n))).1)⟩

end BCF
end
end

/- BrownianCrystallineFlow.ContinuousMap -/
section
open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF

theorem existsContinuousFlow {N : ℕ} {σ f : Field N} {J : Solver N} {g : Force N}
    (h : ∀ w : PathSpace, GoodPath w →
      ∃ U : Y N → ℝ, HasLimit σ J g f w U ∧ MeshStability σ J g f w U) :
    ∃ S : FlowMap N, Continuous S ∧ StronglyMeasurable S ∧
      ∀ w : PathSpace, GoodPath w →
        HasLimit σ J g f w (S w) ∧ MeshStability σ J g f w (S w) := by
  -- Centering retracts the entire path space onto the paths starting at zero.
  let center : PathSpace → PathSpace := fun w => w - ContinuousMap.const ℝ≥0 (w 0)
  have hc : Continuous center :=
    continuous_id.sub (ContinuousMap.continuous_const'.comp (continuous_eval_const 0))
  have hg (w : PathSpace) : GoodPath (center w) :=
    ⟨(center w).continuous, sub_self (w 0)⟩
  choose U hU using fun w : PathSpace => h (center w) (hg w)
  let S : FlowMap N := fun w => ⟨U w, (hU w).1.1⟩
  have hs : Continuous S := by
    apply continuous_iff_seqContinuous.mpr
    intro v w hv
    have ht : Tendsto (fun n => center (v n)) atTop (𝓝 (center w)) := (hc.tendsto w).comp hv
    apply ContinuousMap.tendsto_of_tendstoLocallyUniformly
    exact (hU w).2.approximation (v := fun n => ⇑(center (v n))) (V := fun n => U (v n))
      (fun n => hg (v n)) (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht)
      (fun n => (hU (v n)).1)
  refine ⟨S, hs, hs.stronglyMeasurable, fun w hw => ?_⟩
  have he : center w = w := by
    apply ContinuousMap.ext
    intro t
    change w t - w 0 = w t
    rw [hw.2, sub_zero]
  have hw' := hU w
  rw [he] at hw'
  exact hw'

end BCF
end
end

/- BrownianCrystallineFlow.WulffGeometry -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

variable {φ ρ : Field N} {R : ℝ}

theorem NormData.diff_bound (hρ : NormData ρ) (x y : X N) :
    |ρ x - ρ y| ≤ ρ (x-y) := by
  have he : ρ (y-x) = ρ (x-y) := by
    simpa only [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] using hρ.2.2.1 (-1) (x-y)
  have h₁ := hρ.2.2.2 (x-y) y
  have h₂ := hρ.2.2.2 (y-x) x
  rw [sub_add_cancel] at h₁
  rw [sub_add_cancel, he] at h₂
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem NormData.lip (hρ : NormData ρ) : Lip ρ := by
  apply hρ.lip_of_bound (K := 1) zero_le_one
  intro x y
  rw [one_mul]
  exact hρ.diff_bound x y

theorem wulffSphere_null (hφ : NormData φ) (x : X N) (hR : 0 < R) :
    ∀ᵐ y ∂volume, polar φ (y-x) ≠ R := by
  let W := {y : X N | polar φ (y-x) ≤ R}
  have hf : volume (frontier W) = 0 := (hφ.convexWulff x R).addHaar_frontier volume
  refine ae_iff.mpr (measure_mono_null ?_ hf)
  intro y hy
  have he : polar φ (y-x) = R := Classical.byContradiction hy
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (show y ∈ W from he.le), ?_⟩
  let f : ℝ → X N := fun t => t • (y-x) + x
  have hc : Continuous f := (continuous_id.smul continuous_const).add continuous_const
  have ht : Tendsto f (𝓝[>] 1) (𝓝 y) := by
    simpa only [show f 1 = y by simp [f]] using
      (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht1 : 1 < t := ht'
  change ¬ polar φ (t • (y-x) + x - x) ≤ R
  rw [add_sub_cancel_right, hφ.polar_norm.2.2.1, he,
    abs_of_pos (zero_lt_one.trans ht1)]
  exact not_le.mpr (lt_mul_of_one_lt_left hR ht1)

theorem wulffField_lip (hρ : NormData ρ) (x : X N) (hR : 0 < R) :
    ∃ K, LipschitzWith K (fun y : X N => (max (ρ (y-x)) R)⁻¹ • (y-x)) := by
  obtain ⟨c,C,hc,hC,hb⟩ := hρ.equiv
  let a := fun p : X N => max (ρ (p-x)) R
  let z := fun p : X N => (a p)⁻¹ • (p-x)
  have ha (p : X N) : 0 < a p := hR.trans_le (le_max_right _ _)
  have he (p : X N) : a p • z p = p-x := smul_inv_smul₀ (ha p).ne' _
  have hz (p : X N) : ρ (z p) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (ha p)
    have h := hρ.2.2.1 (a p) (z p)
    rw [he, abs_of_pos (ha p)] at h
    rw [mul_one, ← h]
    exact le_max_left _ _
  refine ⟨⟨2 * C / (R * c), by positivity⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro p q
  rw [dist_eq_norm, dist_eq_norm]
  change ‖z p - z q‖ ≤ 2 * C / (R * c) * ‖p-q‖
  rw [div_mul_eq_mul_div, le_div_iff₀' (mul_pos hR hc), mul_assoc]
  have hid : a p • (z p - z q) = (p-q) + (a q - a p) • z q := by
    rw [smul_sub, he, sub_smul, he]
    abel
  have hd : |a q - a p| ≤ ρ (p-q) := by
    rw [abs_sub_comm]
    refine (abs_max_sub_max_le_abs _ _ R).trans ?_
    simpa only [sub_sub_sub_cancel_right] using hρ.diff_bound (p-x) (q-x)
  calc
    R * (c * ‖z p - z q‖) ≤ a p * ρ (z p - z q) :=
      mul_le_mul (le_max_right _ _) (hb _).1 (by positivity) (ha _).le
    _ = ρ (a p • (z p - z q)) := by rw [hρ.2.2.1, abs_of_pos (ha p)]
    _ ≤ ρ (p-q) + ρ ((a q - a p) • z q) := by rw [hid]; exact hρ.2.2.2 _ _
    _ ≤ ρ (p-q) + ρ (p-q) := by
      rw [hρ.2.2.1]
      exact add_le_add le_rfl ((mul_le_of_le_one_right (abs_nonneg _) (hz q)).trans hd)
    _ ≤ 2 * C * ‖p-q‖ := by linarith [(hb (p-q)).2]

end BCF
end
end

/- BrownianCrystallineFlow.WeakTests -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

variable {φ F u η : Field N} {h : ℝ}

theorem LocalData.mulTest (hf : LocalData F) (he : Continuous η) (hc : HasCompactSupport η) :
    Integrable (fun x => F x * η x) volume := by
  obtain ⟨b, hb⟩ := hf.2 _ hc.isCompact
  have hi : Integrable η volume := he.integrable_of_hasCompactSupport hc
  refine (hi.norm.const_mul b).mono'
    (hf.1.aestronglyMeasurable.mul he.aestronglyMeasurable) ?_
  filter_upwards [(ae_restrict_iff' hc.isCompact.measurableSet).mp hb] with x hx
  by_cases hm : x ∈ tsupport η
  · rw [norm_mul, Real.norm_eq_abs (F x)]
    exact mul_le_mul_of_nonneg_right (hx hm) (norm_nonneg _)
  · simp only [image_eq_zero_of_notMem_tsupport hm, mul_zero, norm_zero, le_refl]

theorem fluxTest (hφ : NormData φ) {z : X N → X N} (hz : AEMeasurable z volume)
    (hb : ∀ᵐ x ∂volume, polar φ (z x) ≤ 1) (he : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) : Integrable (fun x => ⟪z x, gradient η x⟫_ℝ) volume := by
  let R := (InnerProductSpace.toDual ℝ (X N)).symm
  have hg : Continuous (gradient η) :=
    R.continuous.comp (he.continuous_fderiv (by simp))
  have hs : HasCompactSupport (gradient η) :=
    (hc.fderiv ℝ).comp_left (g := R) (map_zero R)
  have hi : Integrable (gradient η) volume := hg.integrable_of_hasCompactSupport hs
  obtain ⟨c, _, hpos, _, hest⟩ := hφ.polar_norm.equiv
  refine (hi.norm.const_mul (1 / c)).mono'
    (hz.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  exact (norm_inner_le_norm (𝕜 := ℝ) (z x) (gradient η x)).trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀' hpos).mpr ((hest _).1.trans hx)) (norm_nonneg _))

theorem Resolves.weakForm (hu : Resolves φ h F u) (hφ : NormData φ) (hf : LocalData F) :
    ∃ z : X N → X N, AEMeasurable z volume ∧
      (∀ᵐ x ∂volume, polar φ (z x) ≤ 1 ∧ ⟪z x, gradient u x⟫_ℝ = φ (gradient u x)) ∧
      ∀ η : Field N, ContDiff ℝ ∞ η → HasCompactSupport η →
        Integrable (fun x => (u x - F x) * η x) volume ∧
        Integrable (fun x => ⟪z x, gradient η x⟫_ℝ) volume ∧
        Integrable (fun x => (u x - F x) * η x + h * ⟪z x, gradient η x⟫_ℝ) volume ∧
        (∫ x, (u x - F x) * η x) = -h * ∫ x, ⟪z x, gradient η x⟫_ℝ := by
  obtain ⟨hl, z, hz, hs, hw⟩ := hu
  refine ⟨z, hz, hs, fun η he hc => ?_⟩
  have hi : Integrable (fun x => (u x - F x) * η x) volume := by
    simp only [sub_mul]
    exact (hl.localData.mulTest he.continuous hc).sub (hf.mulTest he.continuous hc)
  have hj := fluxTest hφ hz (hs.mono fun _ hx => hx.1) he hc
  refine ⟨hi, hj, hi.add (hj.const_mul h), ?_⟩
  have hzero := hw η he hc
  rw [integral_add hi (hj.const_mul h), integral_const_mul] at hzero
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left hzero

end BCF
end
end

/- BrownianCrystallineFlow.BarrierData -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

variable {φ ρ F : Field N} {R L m h : ℝ}

theorem radialMajorant (hρ : NormData ρ) (x : X N) (hR : 0 < R)
    (hf : Lip F) (hm : ∀ y, ρ (y-x) ≤ R → F y ≤ m) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y, F y ≤ m + L * max (ρ (y-x) - R) 0 := by
  obtain ⟨K,hK⟩ := hf
  obtain ⟨c,_,hc,_,he⟩ := hρ.equiv
  have hb (p q : X N) : |F p - F q| ≤ (K:ℝ) / c * ρ (p-q) := by
    have hu := hK.dist_le_mul p q
    rw [Real.dist_eq, dist_eq_norm] at hu
    refine hu.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀' hc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he _).1 K.coe_nonneg
  refine ⟨(K:ℝ) / c, by positivity, fun y => ?_⟩
  rcases le_or_gt (ρ (y-x)) R with hy | hy
  · rw [max_eq_right (sub_nonpos.mpr hy), mul_zero, add_zero]
    exact hm _ hy
  let r := ρ (y-x)
  have hr : 0 < r := hR.trans hy
  let p := (R/r) • (y-x) + x
  have hp : ρ (p-x) ≤ R := by
    dsimp only [p]
    rw [add_sub_cancel_right, hρ.2.2.1, abs_of_pos (div_pos hR hr)]
    exact (div_mul_cancel₀ R hr.ne').le
  have heq : y-p = (1 - R/r) • (y-x) := by
    dsimp only [p]
    rw [sub_smul, one_smul]
    abel
  have hdist : ρ (y-p) = r - R := by
    rw [heq, hρ.2.2.1, abs_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hy.le hr.le))]
    change (1 - R/r) * r = _
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hr.ne']
  have hu := (le_abs_self _).trans (hb y p)
  rw [hdist] at hu
  rw [max_eq_left (sub_nonneg.mpr hy.le)]
  exact (sub_le_iff_le_add'.mp hu).trans (add_le_add (hm p hp) le_rfl)

theorem radialLip (hρ : NormData ρ) (x : X N) (R m : ℝ) (hL : 0 ≤ L) :
    Lip (fun y => m + L * max (ρ (y-x) - R) 0) := by
  apply hρ.lip_of_bound hL
  intro p q
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hL]
  apply mul_le_mul_of_nonneg_left _ hL
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  rw [sub_sub_sub_cancel_right]
  simpa only [sub_sub_sub_cancel_right] using hρ.diff_bound (p-x) (q-x)

theorem divergenceData (hN : 2 ≤ N) (hρ : NormData ρ) (x : X N) (hR : 0 < R) :
    let d : Field N := fun y => if ρ (y-x) ≤ R then (N:ℝ) / R else ((N:ℝ)-1) / ρ (y-x)
    LocalData d ∧ ∀ y, 0 ≤ d y ∧ d y ≤ (N:ℝ) / R := by
  intro d
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hb (y : X N) : 0 ≤ d y ∧ d y ≤ (N:ℝ)/R := by
    dsimp only [d]
    split_ifs with hy
    · exact ⟨by positivity, le_rfl⟩
    have hu := lt_of_not_ge hy
    have hp : 0 ≤ (N:ℝ) - 1 := by linarith
    refine ⟨div_nonneg hp (hR.trans hu).le, ?_⟩
    exact (div_le_div_of_nonneg_left hp hR hu.le).trans
      (div_le_div_of_nonneg_right (sub_le_self _ one_pos.le) hR.le)
  refine ⟨⟨?_, fun _ _ => ⟨(N:ℝ)/R, Eventually.of_forall fun y => ?_⟩⟩, hb⟩
  · have hm : Measurable (fun y : X N => ρ (y-x)) :=
      (hρ.continuous.comp (continuous_id.sub continuous_const)).measurable
    exact (Measurable.ite (measurableSet_le hm measurable_const) measurable_const
      (measurable_const.div hm)).aemeasurable
  · rw [abs_of_nonneg (hb y).1]
    exact (hb y).2

theorem LocalData.sub_const_mul {d : Field N} (hf : LocalData F) (hd : LocalData d) (h : ℝ) :
    LocalData (fun x => F x - h * d x) := by
  refine ⟨hf.1.sub (hd.1.const_mul h), fun K hK => ?_⟩
  obtain ⟨a,ha⟩ := hf.2 K hK
  obtain ⟨b,hb⟩ := hd.2 K hK
  refine ⟨a + |h| * b, ?_⟩
  filter_upwards [ha,hb] with x hx hy
  exact (abs_sub _ _).trans (add_le_add hx (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg h)))

theorem resolves_of_flux {v d : Field N} {z : X N → X N} (hφ : NormData φ)
    (hv : Lip v) (hd : LocalData d) (hz : AEMeasurable z volume)
    (hs : ∀ᵐ y ∂volume, polar φ (z y) ≤ 1 ∧ ⟪z y, gradient v y⟫_ℝ = φ (gradient v y))
    (hw : ∀ η : Field N, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∫ y, ⟪z y, gradient η y⟫_ℝ) = -(∫ y, η y * d y)) (h : ℝ) :
    Resolves φ h (fun y => v y - h * d y) v := by
  refine ⟨hv, z, hz, hs, fun η he hc => ?_⟩
  have hi := hd.mulTest he.continuous hc
  have hj := fluxTest hφ hz (hs.mono fun _ hy => hy.1) he hc
  simp only [sub_sub_cancel, mul_assoc]
  rw [integral_add (hi.const_mul h) (hj.const_mul h), integral_const_mul,
    integral_const_mul, hw η he hc]
  have eq : (fun y => η y * d y) = fun y => d y * η y := funext fun _ => mul_comm _ _
  rw [eq, mul_neg, add_neg_cancel]

end BCF
end
end

/- BrownianCrystallineFlow.Calibration -/
section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

-- At a differentiability point away from the origin, the gradient of the
-- polar norm realizes equality in the duality inequality.
private theorem polarGradientSupport {φ : Field N} (hφ : NormData φ) {u : X N}
    (hu : 0 < polar φ u) (hd : DifferentiableAt ℝ (polar φ) u) :
    ⟪(polar φ u)⁻¹ • u, gradient (polar φ) u⟫_ℝ = φ (gradient (polar φ) u) := by
  have hρ := hφ.polar_norm
  have hc : ConvexOn ℝ univ (polar φ) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ s t hs ht _
    simpa only [hρ.2.2.1, abs_of_nonneg hs, abs_of_nonneg ht, smul_eq_mul] using
      hρ.2.2.2 (s • x) (t • y)
  have he : ⟪gradient (polar φ) u, u⟫_ℝ = polar φ u := by
    rw [inner_gradient_left]
    apply hd.hasFDerivAt.apply_self_eq_of_eventually_homogeneous
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [hρ.2.2.1, abs_of_pos ht, smul_eq_mul]
  have hupper : polar (polar φ) (gradient (polar φ) u) ≤ 1 := by
    refine csSup_le ⟨_, 0, ((hρ.2.1 0).mpr rfl).trans_le zero_le_one, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    have hs := hc.inner_gradient_sub_le hd p
    rw [inner_sub_right, he, sub_le_sub_iff_right] at hs
    rw [real_inner_comm]
    exact hs.trans hp
  have hlower : 1 ≤ polar (polar φ) (gradient (polar φ) u) := by
    apply (mul_le_mul_iff_right₀ hu).mp
    rw [mul_one]
    have h := hρ.inner_le u (gradient (polar φ) u)
    rwa [real_inner_comm, he] at h
  have heq := le_antisymm hlower hupper
  rw [hφ.bipolar_eq] at heq
  rw [real_inner_smul_left, real_inner_comm, he, inv_mul_cancel₀ hu.ne', heq]

theorem wulffCalibration {φ : Field N} (hφ : NormData φ) (x : X N) {R L : ℝ}
    (hR : 0 < R) (hL : 0 ≤ L) (m : ℝ) (hlip : Lip (polar φ))
    (hne : ∀ᵐ y ∂volume, polar φ (y-x) ≠ R) :
    let v : Field N := fun y => m + L * max (polar φ (y-x) - R) 0
    let z : X N → X N := fun y => (max (polar φ (y-x)) R)⁻¹ • (y-x)
    ∀ᵐ y ∂volume, polar φ (z y) ≤ 1 ∧ ⟪z y, gradient v y⟫_ℝ = φ (gradient v y) := by
  intro v z
  obtain ⟨K, hK⟩ := hlip
  have hr : LipschitzWith K (fun y : X N => polar φ (y - x)) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [dist_sub_right] using hK.dist_le_mul (a - x) (b - x)
  filter_upwards [hne, hr.ae_differentiableAt (μ := volume)] with y hy hd
  constructor
  · have hpos : 0 < max (polar φ (y - x)) R := hR.trans_le (le_max_right _ _)
    change polar φ ((max (polar φ (y - x)) R)⁻¹ • (y - x)) ≤ 1
    rw [hφ.polar_norm.2.2.1, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀' hpos, one_mul]
    exact le_max_left _ _
  have ht := hr.continuous.tendsto y
  rcases hy.lt_or_gt with hin | hout
  · have hloc : v =ᶠ[𝓝 y] fun _ => m := by
      filter_upwards [ht.eventually (eventually_lt_nhds hin)] with w hw
      dsimp only [v]
      rw [max_eq_right (sub_nonpos.mpr hw.le), mul_zero, add_zero]
    rw [hloc.gradient_eq, gradient_fun_const, inner_zero_right, (hφ.2.1 0).mpr rfl]
  · have hloc : v =ᶠ[𝓝 y] fun w => m + L * (polar φ (w - x) + -R) := by
      filter_upwards [ht.eventually (eventually_gt_nhds hout)] with w hw
      dsimp only [v]
      rw [max_eq_left (sub_nonneg.mpr hw.le), sub_eq_add_neg _ R]
    have hg : gradient v y = L • gradient (polar φ) (y - x) := by
      rw [hloc.gradient_eq, TauCeti.gradient_const_add]
      change gradient (L • (fun w : X N => polar φ (w - x) + -R)) y = _
      rw [TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial, TauCeti.gradient_add_const]
      simp only [gradient, fderiv_comp_sub]
    have hs := polarGradientSupport hφ (hR.trans hout) ((differentiableAt_comp_sub x).mp hd)
    dsimp only [z]
    rw [hg, real_inner_smul_right, hφ.2.2.1, abs_of_nonneg hL, max_eq_left hout.le, hs]

end BCF
end
end

/- BrownianCrystallineFlow.Divergence -/
section
open Filter MeasureTheory Set
open scoped Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

-- Euler's identity along a ray gives the radial term in the product rule.
private theorem wulffRadialTrace {ρ : Field N} (hρ : NormData ρ) {q : X N} {R : ℝ}
    (hne : ρ q ≠ R) (hd : DifferentiableAt ℝ (fun u => (max (ρ u) R)⁻¹) q) :
    (max (ρ q) R)⁻¹ * (N : ℝ) + fderiv ℝ (fun u => (max (ρ u) R)⁻¹) q q =
      if ρ q ≤ R then (N : ℝ) / R else ((N : ℝ) - 1) / ρ q := by
  let a : Field N := fun u => (max (ρ u) R)⁻¹
  have hc : Continuous (fun t : ℝ => ρ (t • q)) :=
    hρ.continuous.comp (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => ρ (t • q)) (𝓝 1) (𝓝 (ρ q)) := by
    simpa only [one_smul] using hc.tendsto 1
  rcases hne.lt_or_gt with hlt | hgt
  · have hs : (fun t : ℝ => a (t • q)) =ᶠ[𝓝 1] fun _ => (1 : ℝ) • a q := by
      filter_upwards [ht.eventually (eventually_le_nhds hlt)] with t h
      simp only [a, max_eq_right h, max_eq_right hlt.le, one_smul]
    have hda := hd.hasFDerivAt.apply_self_eq_smul_of_eventuallyEq
      (hasDerivAt_const (1 : ℝ) (1 : ℝ)) hs
    rw [hda, zero_smul, add_zero, ite_eq_left hlt.le, max_eq_right hlt.le, div_eq_mul_inv, mul_comm]
  · have hs : (fun t : ℝ => a (t • q)) =ᶠ[𝓝 1] fun t => t⁻¹ • a q := by
      filter_upwards [ht.eventually (eventually_ge_nhds hgt),
        eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with t h hp
      dsimp only [a]
      rw [max_eq_left h, max_eq_left hgt.le, hρ.2.2.1, abs_of_pos hp, mul_inv, smul_eq_mul]
    have hi : HasDerivAt (fun t : ℝ => t⁻¹) (-1) 1 := by
      simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have hda := hd.hasFDerivAt.apply_self_eq_smul_of_eventuallyEq hi hs
    rw [hda, smul_eq_mul, ite_eq_right hgt.not_ge, max_eq_left hgt.le, div_eq_mul_inv]
    ring

theorem wulffDivergence {ρ : Field N} (hρ : NormData ρ) (x : X N) {R : ℝ} (hR : 0 < R)
    (hlip : Lip ρ) (hne : ∀ᵐ y ∂volume, ρ (y - x) ≠ R)
    (hz : ∃ K, LipschitzWith K (fun y : X N => (max (ρ (y - x)) R)⁻¹ • (y - x))) :
    let z : X N → X N := fun y => (max (ρ (y - x)) R)⁻¹ • (y - x)
    let d : Field N := fun y => if ρ (y - x) ≤ R then (N : ℝ) / R else ((N : ℝ) - 1) / ρ (y - x)
    ∀ η : Field N, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∫ y, ⟪z y, gradient η y⟫_ℝ) = -(∫ y, η y * d y) := by
  intro z d η hη hc
  obtain ⟨_, hL⟩ := hlip
  obtain ⟨_, hZ⟩ := hz
  let a : Field N := fun q => (max (ρ q) R)⁻¹
  have ha : ∀ᵐ y ∂volume, DifferentiableAt ℝ a (y - x) := by
    apply (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae
    filter_upwards [(hL.max_const R).ae_differentiableAt (μ := volume)] with q hq
    exact hq.inv (hR.trans_le (le_max_right _ _)).ne'
  -- Global Lipschitz continuity accounts for the interface in the weak derivative.
  have hw : TauCeti.HasWeakFDerivOn volume ⊤ z (fderiv ℝ z) :=
    LocallyLipschitzOn.hasWeakFDerivOn_fderiv hZ.locallyLipschitz.locallyLipschitzOn
  have hdiv : TauCeti.HasWeakDivergenceOn volume ⊤ z d := by
    refine hw.hasWeakDivergenceOn.congr_ae EventuallyEq.rfl ?_
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    filter_upwards [ha, hne] with y hd hny
    have hsub : DifferentiableAt ℝ (fun u : X N => u - x) y :=
      differentiableAt_id.sub_const x
    have hχ : DifferentiableAt ℝ (fun u => a (u - x)) y :=
      DifferentiableAt.comp (f := fun u => u - x) (g := a) y hd hsub
    have htr : LinearMap.trace ℝ (X N) (fderiv ℝ (fun u : X N => u - x) y) = (N : ℝ) := by
      change LinearMap.trace ℝ (X N) (fderiv ℝ (fun u : X N => id u - x) y) = (N : ℝ)
      rw [fderiv_sub_const, fderiv_id, ContinuousLinearMap.coe_id, LinearMap.trace_id,
        finrank_euclideanSpace_fin]
    refine (TauCeti.trace_fderiv_smul hχ hsub).trans ?_
    rw [htr, fderiv_comp_sub x]
    exact wulffRadialTrace hρ hny hd
  exact hdiv.integral_inner_gradient_eq_neg_integral_mul ⟨η, hη, hc, subset_univ _⟩

end BCF
end
end

/- BrownianCrystallineFlow.Wulff -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

variable {φ F : Field N} {J : Solver N} {R m h : ℝ}

theorem upperOnWulff (hN : 2 ≤ N) (hφ : NormData φ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hh : 0 < h)
    (x : X N) (hR : 0 < R) (hf : Lip F) (hm : ∀ y, polar φ (y-x) ≤ R → F y ≤ m) :
    ∀ y, polar φ (y-x) ≤ R → J h F y ≤ m + (N:ℝ) * h / R := by
  have hρ := hφ.polar_norm
  obtain ⟨L,hL,hmaj⟩ := radialMajorant hρ x hR hf hm
  let a := m + (N:ℝ) * h / R
  let v : Field N := fun y => a + L * max (polar φ (y-x) - R) 0
  let d : Field N := fun y =>
    if polar φ (y-x) ≤ R then (N:ℝ) / R else ((N:ℝ)-1) / polar φ (y-x)
  let z : X N → X N := fun y => (max (polar φ (y-x)) R)⁻¹ • (y-x)
  have hv : Lip v := radialLip hρ x R a hL
  obtain ⟨hd,hb⟩ := divergenceData hN hρ x hR
  have hn := wulffSphere_null hφ x hR
  have hz := wulffField_lip hρ x hR
  have hw := wulffDivergence hρ x hR hρ.lip hn hz
  obtain ⟨_,hz'⟩ := hz
  have hs := wulffCalibration hφ x hR hL a hρ.lip hn
  have hv' : Resolves φ h (fun y => v y - h * d y) v :=
    resolves_of_flux (z := z) hφ hv hd hz'.continuous.measurable.aemeasurable hs hw h
  have hcomp (y : X N) : F y ≤ v y - h * d y := by
    have hu : h * d y ≤ (N:ℝ) * h / R := by
      rw [mul_comm (N:ℝ), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hb y).2 hh.le
    dsimp only [v,a]
    linarith [hmaj y]
  intro y hy
  have hu := (hj h hh F hf).compare hv' h₂ hh hf.localData
    (hv.localData.sub_const_mul hd h) (Eventually.of_forall hcomp) y
  simpa only [v, a, max_eq_right (sub_nonpos.mpr hy), mul_zero, add_zero] using hu

theorem resolventOnWulff (hN : 2 ≤ N) (hφ : NormData φ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hh : 0 < h)
    (x : X N) (hR : 0 < R) (hf : Lip F) (m : ℝ) :
    ((∀ y, polar φ (y-x) ≤ R → F y ≤ m) →
      ∀ y, polar φ (y-x) ≤ R → J h F y ≤ m + (N:ℝ) * h / R) ∧
    ((∀ y, polar φ (y-x) ≤ R → m ≤ F y) →
      ∀ y, polar φ (y-x) ≤ R → m - (N:ℝ) * h / R ≤ J h F y) := by
  refine ⟨upperOnWulff hN hφ hj h₂ hh x hR hf, ?_⟩
  intro hm y hy
  have hn : Lip (-F) := by
    obtain ⟨k,hk⟩ := hf
    exact ⟨k,hk.neg⟩
  have hu := upperOnWulff hN hφ hj h₂ hh x hR hn
    (m := -m) (fun u he => neg_le_neg (hm u he)) y hy
  rw [hj.neg hφ h₂ hh hf, Pi.neg_apply] at hu
  linarith

end BCF
end
end

/- BrownianCrystallineFlow.Balls -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

variable {φ σ ρ : Field N} {J : Solver N} {c R h : ℝ}

theorem signedOnSmallerBall (hρ : NormData ρ) (hσ : NormData σ)
    (hc : 0 < c) (hcomp : ∀ y, c * ρ y ≤ σ y) (x : X N)
    {r b : ℝ} (hb : 0 ≤ b) {P : Set (X N)} (hp : ProperPhase P)
    (hball : ∀ y, ρ (y-x) ≤ r+b → y ∈ P) :
    ∀ y, ρ (y-x) ≤ r → sd σ P y ≤ -(c*b) := by
  intro y hy
  have he := ed_toReal_le_of_mem hσ y (hball y (hy.trans (le_add_of_nonneg_right hb)))
  rw [sub_self, (hσ.2.1 0).mpr rfl] at he
  have hd : c * b ≤ (ed σ Pᶜ y).toReal := by
    refine le_ed_toReal hp.2 fun z hz => ?_
    have hz' : r + b < ρ (z-x) := lt_of_not_ge fun h => hz (hball z h)
    have hdiff := (abs_sub_le_iff.mp (hρ.diff_bound (y-x) (z-x))).2
    rw [sub_sub_sub_cancel_right] at hdiff
    have hdist : b ≤ ρ (y-z) := by linarith only [hy, hz', hdiff]
    exact (mul_le_mul_of_nonneg_left hdist hc.le).trans (hcomp _)
  simpa only [sd, zero_sub] using sub_le_sub he hd

theorem ballSurvives (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hh : 0 < h)
    (hc : 0 < c) (hcomp : ∀ y, c * polar φ y ≤ σ y) (x : X N) (hR : 0 < R)
    {P : ℕ → Set (X N)} (hs : Steps σ J 0 0 h P)
    (hinit : ∀ y, polar φ (y-x) ≤ R/2 → y ∈ P 0)
    (k : ℕ) (hk : (k : ℝ) * h ≤ c * R^2 / (64 * (N:ℝ))) :
    ∀ y, polar φ (y-x) ≤ R/4 → y ∈ P k := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_two.trans_le hN)
  let b := 16 * (N : ℝ) * h / (c * R)
  let r (j : ℕ) := R / 2 - (j : ℝ) * b
  have hb : 0 < b := by unfold b; positivity
  have hquarter : 0 < R / 4 := by positivity
  have hbudget : (k : ℝ) * b ≤ R / 4 := by
    have hbound := (le_div_iff₀ (show 0 < 64 * (N : ℝ) by positivity)).mp hk
    unfold b
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hc hR)]
    linarith only [hbound]
  have hr (j : ℕ) (hjk : j ≤ k) : R / 4 ≤ r j := by
    have hjb := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hb.le).trans hbudget
    unfold r
    linarith only [hjb]
  have hstep (j : ℕ) : r (j+1) + b = r j := by
    simp only [r, Nat.cast_add, Nat.cast_one]
    ring
  -- Strict negativity puts the smaller ball in every permitted next phase.
  have hstrict : -(c * b) + (N : ℝ) * h / (R / 4) < 0 := by
    have hcb : c * b = 16 * (N : ℝ) * h / R := by
      unfold b
      rw [← mul_div_assoc, mul_div_mul_left _ _ hc.ne']
    have hlt : (N : ℝ) * h / (R / 4) < c * b := by
      rw [hcb, div_div_eq_mul_div, div_lt_div_iff_of_pos_right hR]
      linarith only [mul_pos hn hh]
    linarith only [hlt]
  have hball (j : ℕ) (hjk : j ≤ k) : ∀ y, polar φ (y-x) ≤ r j → y ∈ P j := by
    induction j with
    | zero => simpa only [r, Nat.cast_zero, zero_mul, sub_zero] using hinit
    | succ j ih =>
      have hprev := ih ((Nat.le_succ j).trans hjk)
      intro y hy
      by_cases hp : ProperPhase (P j)
      · have hsmall := signedOnSmallerBall hφ.polar_norm hσ hc hcomp x (r := r (j+1)) hb.le hp
          (by rw [hstep]; exact hprev)
        have hrad := hr (j+1) hjk
        have hres := (resolventOnWulff hN hφ hj h₂ hh x (hquarter.trans_le hrad)
          (sd_lip hσ hp) (-(c * b))).1 hsmall y hy
        have hcost := div_le_div_of_nonneg_left (mul_pos hn hh).le hquarter hrad
        apply ((hs j).2 hp).1
        change update σ J 0 0 h j (P j) y < 0
        simpa only [update, Pi.zero_apply, intervalIntegral.integral_zero, sub_zero, add_zero]
          using hres.trans_lt ((add_le_add_right hcost _).trans_lt hstrict)
      · rw [(hs j).1 hp]
        apply hprev y
        rw [← hstep j]
        exact hy.trans (le_add_of_nonneg_right hb.le)
  exact fun y hy => hball k le_rfl y (hy.trans (hr k le_rfl))

end BCF
end
end

/- BrownianCrystallineFlow.Telescoping -/
section
open Finset

noncomputable section
namespace BCF
variable {μ K d M h T : ℝ} {b D : ℕ → ℝ} {m : ℕ} {α : Type*} {P₀ Q₀ : Set α}

theorem gapIterateBound {Valid : ℕ → ℝ → Prop} (hμ : 1 ≤ μ)
    (hstart : 0 < d ∨ (d = 0 ∧ Q₀ = P₀ᶜ)) (hinit : Valid 0 d)
    (hstep : ∀ j < m, ∀ r, Valid j r → (0 < r ∨ (j = 0 ∧ r = 0 ∧ Q₀ = P₀ᶜ)) →
      Valid (j + 1) (max (r + (b (j + 1) - b j)) 0 / μ))
    (hpos : ∀ k, 0 < k → k ≤ m → 0 < d + ∑ j ∈ range k, μ ^ j * (b (j + 1) - b j)) :
    Valid m ((d + ∑ j ∈ range m, μ ^ j * (b (j + 1) - b j)) / μ ^ m) := by
  have hμp : 0 < μ := zero_lt_one.trans_le hμ
  let R (k : ℕ) := (d + ∑ j ∈ range k, μ ^ j * (b (j + 1) - b j)) / μ ^ k
  have hzero : R 0 = d := by simp only [R, sum_range_zero, add_zero, pow_zero, div_one]
  have hR (k : ℕ) (hk : 0 < k) (hkm : k ≤ m) : 0 < R k :=
    div_pos (hpos k hk hkm) (pow_pos hμp k)
  have hnext (j : ℕ) : R (j + 1) = (R j + (b (j + 1) - b j)) / μ := by
    unfold R
    rw [sum_range_succ, ← add_assoc, pow_succ, ← div_div, add_div,
      mul_div_cancel_left₀ _ (pow_pos hμp j).ne']
  have hv (k : ℕ) (hk : k ≤ m) : Valid k (R k) := by
    induction k with
    | zero => rwa [hzero]
    | succ j ih =>
      have hjm : j < m := Nat.succ_le_iff.mp hk
      have hguard : 0 < R j ∨ (j = 0 ∧ R j = 0 ∧ Q₀ = P₀ᶜ) := by
        by_cases hj : j = 0
        · rw [hj, hzero]
          exact hstart.imp_right fun h => ⟨rfl, h⟩
        · exact Or.inl (hR j (Nat.pos_of_ne_zero hj) hjm.le)
      have hs := hstep j hjm (R j) (ih hjm.le) hguard
      have hn := (hR (j + 1) (Nat.succ_pos j) hk).le
      rw [hnext, le_div_iff₀ hμp, zero_mul] at hn
      rw [max_eq_left hn] at hs
      rw [hnext]
      exact hs
  exact hv m le_rfl

theorem gapIterate (hμ : 1 ≤ μ) (hstart : 0 < D 0 ∨ (D 0 = 0 ∧ Q₀ = P₀ᶜ))
    (hstep : ∀ j < m, (0 < D j ∨ (j = 0 ∧ D j = 0 ∧ Q₀ = P₀ᶜ)) →
      max (D j + (b (j + 1) - b j)) 0 / μ ≤ D (j + 1))
    (hpos : ∀ k, 0 < k → k ≤ m → 0 < D 0 + ∑ j ∈ range k, μ ^ j * (b (j + 1) - b j)) :
    D 0 + ∑ j ∈ range m, μ ^ j * (b (j + 1) - b j) ≤ μ ^ m * D m := by
  have hμp : 0 < μ := zero_lt_one.trans_le hμ
  apply (div_le_iff₀' (pow_pos hμp m)).mp
  refine gapIterateBound (Valid := fun j r => r ≤ D j) hμ hstart le_rfl ?_ hpos
  intro j hj r hr hguard
  have hg : 0 < D j ∨ (j = 0 ∧ D j = 0 ∧ Q₀ = P₀ᶜ) := by
    rcases hguard with h | ⟨rfl, _⟩
    · exact Or.inl (h.trans_le hr)
    · exact hstart.imp_right fun h => ⟨rfl, h⟩
  refine LE.le.trans ?_ (hstep j hj hg)
  exact div_le_div_of_nonneg_right (max_le_max_right _ (add_le_add hr le_rfl)) hμp.le

theorem weightedIncrementZero (μ : ℝ) (b : ℕ → ℝ) :
    ∑ j ∈ range 0, μ ^ j * (b (j + 1) - b j) = 0 := by
  exact sum_range_zero _

theorem weightedIncrementUnit (b : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range m, (1 : ℝ) ^ j * (b (j + 1) - b j) = b m - b 0 := by
  simp only [one_pow, one_mul, sum_range_sub]

theorem weightedIncrementPos (hμ : 1 ≤ μ) (hm : 1 ≤ m)
    (hb : ∀ j < m, b j < b (j + 1)) :
    0 < ∑ j ∈ range m, μ ^ j * (b (j + 1) - b j) := by
  refine sum_pos (fun j hj => ?_) ⟨0, mem_range.mpr hm⟩
  exact mul_pos (pow_pos (zero_lt_one.trans_le hμ) j) (sub_pos.mpr (hb j (mem_range.mp hj)))

theorem weightedIncrementBound (hμ : 1 ≤ μ) (hm : 1 ≤ m) (hb : b 0 = 0)
    (hK : ∀ j ≤ m, |b j| ≤ K) :
    |∑ j ∈ range m, μ ^ j * (b (j + 1) - b j)| ≤ (2 * μ ^ (m - 1) - 1) * K := by
  have hparts := sum_range_by_parts (fun j => μ ^ j) (fun j => b (j + 1) - b j) m
  simp only [smul_eq_mul, sum_range_sub b, hb, sub_zero] at hparts
  have hpow : 0 ≤ μ ^ (m - 1) := pow_nonneg (zero_le_one.trans hμ) _
  have hg (j : ℕ) : 0 ≤ μ ^ (j + 1) - μ ^ j :=
    sub_nonneg.mpr (pow_le_pow_right₀ hμ (Nat.le_succ j))
  rw [hparts]
  refine (abs_sub _ _).trans ?_
  calc
    _ ≤ μ ^ (m - 1) * K + ∑ j ∈ range (m - 1), (μ ^ (j + 1) - μ ^ j) * K := by
      refine add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_))
      · rw [abs_mul, abs_of_nonneg hpow]
        exact mul_le_mul_of_nonneg_left (hK m le_rfl) hpow
      · have hjm : j + 1 ≤ m :=
          (Nat.add_le_add_right (mem_range.mp hj).le 1).trans_eq (Nat.sub_add_cancel hm)
        rw [abs_mul, abs_of_nonneg (hg j)]
        exact mul_le_mul_of_nonneg_left (hK (j + 1) hjm) (hg j)
    _ = _ := by
      rw [← sum_mul, sum_range_sub (fun j => μ ^ j), pow_zero, ← add_mul, two_mul,
        add_sub_assoc]

theorem discreteGrowthBound (hM : 0 ≤ M) (hh : 0 < h) (hmT : (m : ℝ) * h ≤ T) :
    (1 + M * h) ^ m ≤ Real.exp (M * T) := by
  have hbase : 0 ≤ 1 + M * h := add_nonneg zero_le_one (mul_nonneg hM hh.le)
  have hle : 1 + M * h ≤ Real.exp (M * h) :=
    (add_comm 1 _).trans_le (Real.add_one_le_exp _)
  refine (pow_le_pow_left₀ hbase hle m).trans ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hmT hM

theorem weightedIncrementExpBound (hM : 0 ≤ M) (hh : 0 < h) (hmT : (m : ℝ) * h ≤ T)
    (hb : b 0 = 0) (hK : ∀ j ≤ m, |b j| ≤ K) :
    |∑ j ∈ range m, (1 + M * h) ^ j * (b (j + 1) - b j)| ≤
      (2 * Real.exp (M * T) - 1) * K := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 (Nat.zero_le m))
  have hμ : 1 ≤ 1 + M * h := le_add_of_nonneg_right (mul_nonneg hM hh.le)
  have hg := discreteGrowthBound hM hh hmT
  by_cases hm : m = 0
  · rw [hm, weightedIncrementZero, abs_zero, two_mul]
    have he : 1 ≤ Real.exp (M * T) := (one_le_pow₀ hμ).trans hg
    exact mul_nonneg (sub_nonneg.mpr (he.trans (le_add_of_nonneg_right (zero_le_one.trans he)))) hK0
  · refine (weightedIncrementBound hμ (Nat.one_le_iff_ne_zero.mpr hm) hb hK).trans ?_
    have he := (pow_le_pow_right₀ hμ (Nat.sub_le m 1)).trans hg
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_left he zero_le_two) _) hK0

end BCF
end
end

/- BrownianCrystallineFlow.Examples -/
section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ} {e : X N}

theorem normData_euclidean : NormData (fun x : X N ↦ ‖x‖) := by
  refine ⟨norm_nonneg, fun _ ↦ norm_eq_zero, ?_, norm_add_le⟩
  intro r x
  change ‖r • x‖ = |r| * ‖x‖
  rw [norm_smul, Real.norm_eq_abs]

theorem polar_euclidean :
    polar (fun x : X N ↦ ‖x‖) = (fun x : X N ↦ ‖x‖) := by
  funext x
  apply le_antisymm
  · unfold polar
    refine csSup_le ⟨_, 0, by simp, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (real_inner_le_norm p x).trans (mul_le_of_le_one_left (norm_nonneg x) hp)
  · by_cases hx : x = 0
    · subst x
      rw [norm_zero]
      exact normData_euclidean.polar_norm.1 _
    have h := normData_euclidean.inner_le x x
    rw [real_inner_self_eq_norm_mul_norm] at h
    exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hx)).mp h

theorem localForce_zero (σ : Field N) : LocalForce σ 0 := by
  refine ⟨aemeasurable_const (b := (0 : ℝ)), fun _ _ ↦ ⟨0, 0, le_rfl, le_rfl, ?_⟩⟩
  exact Eventually.of_forall fun _ ↦ by simp [Bounds]

private theorem unit_inner_self (he : ‖e‖ = 1) : ⟪e, e⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_mul_norm, he, mul_one]

theorem halfSpace_proper (he : ‖e‖ = 1) :
    ProperPhase {x : X N | ⟪e, x⟫_ℝ ≤ 0} := by
  refine ⟨⟨0, by simp⟩, ⟨e, ?_⟩⟩
  rw [mem_compl_iff, mem_ofPred_eq, not_le, unit_inner_self he]
  exact zero_lt_one

private theorem halfSpace_subset_closure (he : ‖e‖ = 1) :
    {x : X N | ⟪e, x⟫_ℝ ≤ 0} ⊆ closure {x : X N | ⟪e, x⟫_ℝ < 0} := by
  intro x hx
  change ⟪e, x⟫_ℝ ≤ 0 at hx
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨x - (ε / 2) • e, ?_, ?_⟩
  · rw [mem_ofPred_eq, inner_sub_right, real_inner_smul_right, unit_inner_self he, mul_one]
    exact sub_neg.mpr (hx.trans_lt (half_pos hε))
  · rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, he, mul_one,
      abs_of_pos (half_pos hε)]
    exact half_lt_self hε

theorem halfSpace_regular (he : ‖e‖ = 1) :
    {x : X N | ⟪e, x⟫_ℝ ≤ 0} = closure (interior {x : X N | ⟪e, x⟫_ℝ ≤ 0}) := by
  have hc : Continuous (fun x ↦ ⟪e, x⟫_ℝ) := continuous_const.inner continuous_id
  refine Subset.antisymm ((halfSpace_subset_closure he).trans (closure_mono ?_))
    (closure_minimal interior_subset (isClosed_le hc continuous_const))
  refine interior_maximal ?_ (isOpen_lt hc continuous_const)
  exact fun x hx ↦ (show ⟪e, x⟫_ℝ < 0 from hx).le

-- This formula covers both choices of the boundary, including the open complement.
private theorem ed_halfSpace (he : ‖e‖ = 1) {P : Set (X N)}
    (hopen : {y | ⟪e, y⟫_ℝ < 0} ⊆ P) (hclosed : P ⊆ {y | ⟪e, y⟫_ℝ ≤ 0})
    (x : X N) : (ed (fun y ↦ ‖y‖) P x).toReal = max ⟪e, x⟫_ℝ 0 := by
  have hp : P.Nonempty := by
    refine ⟨-e, hopen ?_⟩
    rw [mem_ofPred_eq, inner_neg_right, neg_lt_zero, unit_inner_self he]
    exact zero_lt_one
  apply le_antisymm
  · let r := max ⟪e, x⟫_ℝ 0
    have hr : 0 ≤ r := le_max_right _ _
    have hy : x - r • e ∈ closure P := by
      apply closure_mono hopen
      apply halfSpace_subset_closure he
      rw [mem_ofPred_eq, inner_sub_right, real_inner_smul_right, unit_inner_self he, mul_one]
      exact sub_nonpos.mpr (le_max_left _ _)
    refine (ed_toReal_le_of_mem_closure normData_euclidean continuous_norm x hy).trans_eq ?_
    rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, he, mul_one]
  · refine max_le (le_ed_toReal hp ?_) ENNReal.toReal_nonneg
    intro y hy
    have h : ⟪e, y⟫_ℝ ≤ 0 := hclosed hy
    calc
      ⟪e, x⟫_ℝ ≤ ⟪e, x⟫_ℝ - ⟪e, y⟫_ℝ := by
        simpa only [sub_zero] using sub_le_sub_left h ⟪e, x⟫_ℝ
      _ = ⟪e, x - y⟫_ℝ := (inner_sub_right e x y).symm
      _ ≤ ‖x - y‖ := by simpa only [he, one_mul] using real_inner_le_norm e (x - y)

theorem sd_halfSpace (he : ‖e‖ = 1) (x : X N) :
    sd (fun y ↦ ‖y‖) {y | ⟪e, y⟫_ℝ ≤ 0} x = ⟪e, x⟫_ℝ := by
  have hsub (u : X N) : {y | ⟪u, y⟫_ℝ < 0} ⊆ {y | ⟪u, y⟫_ℝ ≤ 0} :=
    fun y hy ↦ (show ⟪u, y⟫_ℝ < 0 from hy).le
  have hc : {y | ⟪e, y⟫_ℝ ≤ 0}ᶜ = {y | ⟪-e, y⟫_ℝ < 0} := by
    ext y
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, inner_neg_left, neg_lt_zero]
  have hn : ‖-e‖ = 1 := (norm_neg e).trans he
  rw [sd, hc, ed_halfSpace he (hsub e) (Subset.refl _),
    ed_halfSpace hn (Subset.refl _) (hsub (-e)), inner_neg_left,
    max_zero_sub_max_neg_zero_eq_self]

theorem halfSpace_porosity (he : ‖e‖ = 1) (x : X N) (d : ℝ) (hd : 0 < d) :
    ∃ z, ‖z - x‖ ≤ d ∧ d ≤ |sd (fun y ↦ ‖y‖) {y | ⟪e, y⟫_ℝ ≤ 0} z| := by
  have hnorm : ‖d • e‖ = d := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd, he, mul_one]
  obtain hx | hx := le_total 0 ⟪e, x⟫_ℝ
  · refine ⟨x + d • e, by rw [add_sub_cancel_left, hnorm], ?_⟩
    rw [sd_halfSpace he, inner_add_right, real_inner_smul_right, unit_inner_self he, mul_one]
    exact (le_add_of_nonneg_left hx).trans (le_abs_self _)
  · refine ⟨x - d • e, by rw [sub_sub_cancel_left, norm_neg, hnorm], ?_⟩
    rw [sd_halfSpace he, inner_sub_right, real_inner_smul_right, unit_inner_self he, mul_one]
    refine le_trans ?_ (neg_le_abs _)
    rw [neg_sub]
    simpa only [sub_zero] using sub_le_sub_left hx d

theorem initial_halfSpace (he : ‖e‖ = 1) :
    Initial (fun y ↦ ‖y‖) {y | ⟪e, y⟫_ℝ ≤ 0} := by
  refine ⟨halfSpace_proper he, halfSpace_regular he, 1, 1, zero_lt_one, zero_lt_one, ?_⟩
  intro x d hd _
  rw [one_mul]
  exact halfSpace_porosity he x d hd

theorem resolves_const {φ : Field N} (hφ : NormData φ) (h c : ℝ) :
    Resolves φ h (fun _ ↦ c) (fun _ ↦ c) := by
  refine ⟨⟨0, LipschitzWith.const c⟩, fun _ ↦ 0, aemeasurable_const, ?_, ?_⟩
  · refine Eventually.of_forall fun x ↦ ⟨?_, ?_⟩
    · exact ((hφ.polar_norm.2.1 0).mpr rfl).trans_le zero_le_one
    · rw [inner_zero_left, gradient_fun_const, (hφ.2.1 0).mpr rfl]
  · intro η _ _
    simp

theorem euclideanPlaneData :
    let a : Field 2 := fun x ↦ ‖x‖
    let E := {x : X 2 | x 0 ≤ 0}
    NormData a ∧ polar a = a ∧ LocalForce (polar a) 0 ∧ Initial (polar a) E ∧
    (∀ x, sd (polar a) E x = x 0) ∧
    (∀ J w h, closedPhase (polar a) J 0 (sd (polar a) E) w h 0 0 = E) ∧
    ∀ h c : ℝ, Resolves a h (fun _ ↦ c) (fun _ ↦ c) := by
  let u : X 2 := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one (0 : Fin 2)
  have hcoord (x : X 2) : ⟪u, x⟫_ℝ = x 0 := by simp [u, EuclideanSpace.inner_single_left]
  have hi : Initial (fun y ↦ ‖y‖) {x : X 2 | x 0 ≤ 0} := by
    simpa only [hcoord] using initial_halfSpace hu
  dsimp only
  rw [polar_euclidean]
  refine ⟨normData_euclidean, rfl, localForce_zero _, hi, ?_, ?_, resolves_const normData_euclidean⟩
  · intro x
    simpa only [hcoord] using sd_halfSpace hu x
  · intro J w h
    exact initialClosedPhase normData_euclidean hi h

end BCF
end
end

/- BrownianCrystallineFlow.BallComparison -/
section
open Filter MeasureTheory Set
open scoped NNReal

noncomputable section
namespace BCF
variable {N : ℕ} {σ φ f : Field N} {J : Solver N} {g : Force N} {w : Signal}
    {h T G M D : ℝ} {P Q : ℕ → Set (X N)} {j k : ℕ}

-- An empty phase stays empty, for every allowed choice of the next phase.
private theorem Steps.nonempty_of_next (hP : Steps σ J g w h P)
    (hnext : (P (j + 1)).Nonempty) : (P j).Nonempty := by
  by_contra he
  rw [(hP j).1 (fun hp => he hp.1)] at hnext
  exact he hnext

theorem ballComparisonStep (hσ : NormData σ) (hφ : NormData φ) (hJ : IsSolver φ J)
    (h₂ : CMNP.compare φ) (hg : Joint g) (hh : 0 < h) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hP : Steps σ J g w h P) (hQ : Steps σ J 0 0 h Q)
    (hj : ((j : ℝ) + 1) * h ≤ T) (hD : 0 < D)
    (hsep : ∀ x ∈ P j, ∀ y ∈ Q k, D ≤ σ (x - y)) :
    ∀ x ∈ P (j + 1), ∀ y ∈ Q (k + 1),
      max (D + (w (((j : ℝ) + 1) * h).toNNReal - w ((j : ℝ) * h).toNNReal) - G * h) 0 ≤
        σ (x - y) := by
  intro x hx y hy
  obtain ⟨p, hp⟩ := hP.nonempty_of_next ⟨x, hx⟩
  obtain ⟨q, hq⟩ := hQ.nonempty_of_next ⟨y, hy⟩
  -- With two surviving phases, the positive gap rules out either being full.
  have hdis (u : X N) (hu : u ∈ P j) (hv : u ∈ Q k) : False :=
    hD.not_ge ((hsep u hu u hv).trans_eq ((hσ.2.1 _).mpr (sub_self u)))
  have hp' : ProperPhase (P j) := ⟨⟨p, hp⟩, q, fun hq' => hdis q hq' hq⟩
  have hq' : ProperPhase (Q k) := ⟨⟨q, hq⟩, p, hdis p hp⟩
  let a := (j : ℝ) * h
  let b := ((j : ℝ) + 1) * h
  let F : Field N := fun u => ∫ s in a..b, g u s
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hab : a < b := mul_lt_mul_of_pos_right (lt_add_one _) hh
  have hlen : b - a = h := by
    rw [show b = a + h by simp only [a, b, add_mul, one_mul], add_sub_cancel_left]
  obtain ⟨_, hsize, hdiff⟩ :=
    cellBounds hσ.continuous ((hσ.2.1 0).mpr rfl) hg hb ha hab.le hj
  rw [hlen] at hsize hdiff
  have hy' : update σ J 0 0 h k (Q k) y ≤ 0 := ((hQ k).2 hq').2 hy
  have hy0 : J h (sd σ (Q k)) y ≤ 0 := by
    simpa only [update, Pi.zero_apply, intervalIntegral.integral_zero, add_zero, sub_zero] using hy'
  exact ballGapStep (F := F) (A := G * h) (c := w b.toNNReal - w a.toNNReal)
    hσ hφ hJ h₂ hh (mul_nonneg hM hh.le) hp' hq' (Or.inl ⟨hD, hsep⟩)
    hdiff (fun u => (abs_le.mp (hsize u)).1) x y (((hP j).2 hp').2 hx) hy0

theorem ballComparison (hσ : NormData σ) (hφ : NormData φ) (hJ : IsSolver φ J)
    (h₂ : CMNP.compare φ) (hg : Joint g) (hh : 0 < h) (_hG : 0 ≤ G) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hP : Steps σ J g w h P) (hQ : Steps σ J 0 0 h Q)
    (hT : ((j : ℝ) + (k : ℝ)) * h ≤ T) (hD : 0 < D)
    (hsep : ∀ x ∈ P j, ∀ y ∈ Q 0, D ≤ σ (x - y))
    (hpos : ∀ i ≤ k, 0 < D + (w (((j : ℝ) + (i : ℝ)) * h).toNNReal -
      w ((j : ℝ) * h).toNNReal) - G * ((i : ℝ) * h)) :
    ∀ x ∈ P (j + k), ∀ y ∈ Q k,
      D + (w (((j : ℝ) + (k : ℝ)) * h).toNNReal - w ((j : ℝ) * h).toNNReal) -
        G * ((k : ℝ) * h) ≤ σ (x - y) := by
  let gap (i : ℕ) := D + (w (((j : ℝ) + (i : ℝ)) * h).toNNReal - w ((j : ℝ) * h).toNNReal) -
    G * ((i : ℝ) * h)
  have hgap (i : ℕ) (hi : i ≤ k) :
      0 < gap i ∧ ∀ x ∈ P (j + i), ∀ y ∈ Q i, gap i ≤ σ (x - y) := by
    induction i with
    | zero =>
      simpa only [gap, Nat.add_zero, Nat.cast_zero, add_zero, sub_self, zero_mul,
        mul_zero, sub_zero] using And.intro hD hsep
    | succ i ih =>
      obtain ⟨hposi, hsepi⟩ := ih ((Nat.le_succ i).trans hi)
      have ht : (((j + i : ℕ) : ℝ) + 1) * h ≤ T := by
        rw [Nat.cast_add, add_assoc, ← Nat.cast_succ]
        exact (mul_le_mul_of_nonneg_right
          (add_le_add_right (Nat.cast_le.mpr hi) (j : ℝ)) hh.le).trans hT
      have hs := ballComparisonStep (j := j + i) (k := i) hσ hφ hJ h₂ hg hh hM hb hP hQ
        ht hposi hsepi
      refine ⟨hpos _ hi, fun x hx y hy => ?_⟩
      refine le_trans ?_ ((le_max_left _ _).trans (hs x hx y hy))
      unfold gap
      rw [Nat.cast_succ, Nat.cast_add, add_assoc (j : ℝ) (i : ℝ) 1]
      exact le_of_eq (by ring)
  exact (hgap k le_rfl).2

theorem FreeChoice.ballComparison_compl (hσ : NormData σ) (hφ : NormData φ) (hJ : IsSolver φ J)
    (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hP : FreeChoice σ J g f w h P) (hQ : Steps σ J 0 0 h Q)
    (hT : ((j : ℝ) + (k : ℝ)) * h ≤ T) (hD : 0 < D)
    (hsep : ∀ x ∈ (P j)ᶜ, ∀ y ∈ Q 0, D ≤ σ (x - y))
    (hpos : ∀ i ≤ k, 0 < D - (w (((j : ℝ) + (i : ℝ)) * h).toNNReal -
      w ((j : ℝ) * h).toNNReal) - G * ((i : ℝ) * h)) :
    ∀ x ∈ (P (j + k))ᶜ, ∀ y ∈ Q k,
      D - (w (((j : ℝ) + (k : ℝ)) * h).toNNReal - w ((j : ℝ) * h).toNNReal) -
        G * ((k : ℝ) * h) ≤ σ (x - y) := by
  have hc := hP.complement (fun i hi => update_compl hσ hφ hg hJ h₂ w hh i hi)
  have hj : Joint (-g) := by
    have h := hg.1
    unfold Joint at h ⊢
    exact h.neg
  have hb' : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ (-g) G M t := by
    refine hb.mono fun t ht => ⟨fun x => ?_, fun x y => ?_⟩
    · simpa only [Pi.neg_apply, abs_neg] using ht.1 x
    · simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm (g y t)] using ht.2 x y
  have he (u v : ℝ≥0) : D + ((-w) u - (-w) v) = D - (w u - w v) := by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, sub_eq_add_neg D, neg_sub]
  have hp (i : ℕ) (hi : i ≤ k) :
      0 < D + ((-w) (((j : ℝ) + (i : ℝ)) * h).toNNReal - (-w) ((j : ℝ) * h).toNNReal) -
        G * ((i : ℝ) * h) := by
    rw [he]
    exact hpos i hi
  simpa only [he] using
    ballComparison hσ hφ hJ h₂ hj hh hG hM hb' hc.2.2 hQ hT hD hsep hp

end BCF
end
end

/- BrownianCrystallineFlow.GridPersistence -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

variable {φ σ f : Field N} {J : Solver N} {g : Force N} {w : Signal}
    {h T G M c R : ℝ} {j k : ℕ}

def GridDuration (N : ℕ) (w : Signal) (h T G c R : ℝ) (j k : ℕ) : Prop :=
  ((j:ℝ) + (k:ℝ)) * h ≤ T ∧ (k:ℝ) * h ≤ c * R^2 / (64 * (N:ℝ)) ∧
  ∀ i ≤ k, G * ((i:ℝ) * h) +
    |w (((j:ℝ)+(i:ℝ)) * h).toNNReal - w ((j:ℝ)*h).toNNReal| ≤ c * R / 4

theorem twoPhasePersistence (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h)
    (hc : 0 < c) (hcomp : ∀ y, c * polar φ y ≤ σ y) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (x : X N) (hR : 0 < R) (hd : GridDuration N w h T G c R j k)
    {P : ℕ → Set (X N)} (hp : FreeChoice σ J g f w h P) :
    ((∀ y, polar φ (y-x) ≤ R → y ∈ P j) →
      ∀ y, polar φ (y-x) ≤ R/4 → y ∈ P (j+k)) ∧
    ((∀ y, polar φ (y-x) ≤ R → y ∉ P j) →
      ∀ y, polar φ (y-x) ≤ R/4 → y ∉ P (j+k)) := by
  let Q := closedPhase σ J 0 (fun y => polar φ (y-x)) 0 h (R/2)
  have hQ : Steps σ J 0 0 h Q := closedSteps _
  have hbq : ∀ y, polar φ (y-x) ≤ R/4 → y ∈ Q k :=
    ballSurvives hN hφ hσ hj h₂ hh hc hcomp x hR hQ (fun _ hy => hy) k hd.2.1
  let D := c * R / 2
  have hD : 0 < D := by unfold D; positivity
  have sep {u v : X N} (hu : R < polar φ (u-x)) (hv : v ∈ Q 0) : D ≤ σ (u-v) := by
    change polar φ (v-x) ≤ R/2 at hv
    have hu' := (le_abs_self _).trans (hφ.polar_norm.diff_bound (u-x) (v-x))
    rw [sub_sub_sub_cancel_right] at hu'
    refine le_trans ?_ (hcomp _)
    change c * R / 2 ≤ _
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  let b := fun i : ℕ => w (((j:ℝ)+(i:ℝ)) * h).toNNReal - w ((j:ℝ)*h).toNNReal
  have hm (i : ℕ) (hi : i ≤ k) : G * ((i:ℝ) * h) + |b i| ≤ c * R / 4 :=
    hd.2.2 i hi
  constructor
  · intro hin y hy
    by_contra hn
    have hp' (i : ℕ) (hi : i ≤ k) : 0 < D - b i - G * ((i:ℝ)*h) := by
      unfold D
      linarith [hm i hi, le_abs_self (b i), mul_pos hc hR]
    have hs := FreeChoice.ballComparison_compl hσ hφ hj h₂ hg hh hG hM hb hp hQ hd.1 hD
      (fun u hu _ hv => sep (lt_of_not_ge fun h => hu (hin u h)) hv) hp'
      y hn y (hbq y hy)
    exact (hp' k le_rfl).not_ge (hs.trans_eq ((hσ.2.1 _).mpr (sub_self y)))
  · intro hout y hy hn
    have hp' (i : ℕ) (hi : i ≤ k) : 0 < D + b i - G * ((i:ℝ)*h) := by
      unfold D
      linarith [hm i hi, neg_le_abs (b i), mul_pos hc hR]
    have hs := ballComparison hσ hφ hj h₂ hg.1 hh hG hM hb hp.2.2 hQ hd.1 hD
      (fun u hu _ hv => sep (lt_of_not_ge fun h => hout u h hu) hv) hp'
      y hn y (hbq y hy)
    exact (hp' k le_rfl).not_ge (hs.trans_eq ((hσ.2.1 _).mpr (sub_self y)))

theorem largeGridRadius (hN : 2 ≤ N) (hc : 0 < c) (hh : 0 < h) (w : Signal)
    (k : ℕ) (hT : (k : ℝ) * h ≤ T) (G : ℝ) :
    ∃ R : ℝ, 0 < R ∧ GridDuration N w h T G c R 0 k := by
  let B (i : ℕ) := G * ((i:ℝ) * h) +
    |w (((0:ℝ)+(i:ℝ)) * h).toNNReal - w ((0:ℝ)*h).toNNReal|
  obtain ⟨b,hb⟩ := ((Set.finite_Iic k).image B).bddAbove
  let L := (k:ℝ) * h * (64 * (N:ℝ))
  have hL : 0 ≤ L/c :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hh.le) (by positivity)) hc.le
  let R := max (1 + L/c) ((4*b)/c)
  have hr : 1 ≤ R := (le_add_of_nonneg_right hL).trans (le_max_left _ _)
  have hl : L/c ≤ R := (le_add_of_nonneg_left zero_le_one).trans (le_max_left _ _)
  have hu : (4*b)/c ≤ R := le_max_right _ _
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_two.trans_le hN)
  refine ⟨R,zero_lt_one.trans_le hr, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_zero, zero_add] using hT
  · apply (le_div_iff₀ (show 0 < 64 * (N:ℝ) by positivity)).mpr
    exact ((div_le_iff₀' hc).mp hl).trans
      (mul_le_mul_of_nonneg_left (by nlinarith : R ≤ R^2) hc.le)
  · intro i hi
    rw [Nat.cast_zero]
    have hbi : B i ≤ b := hb (mem_image_of_mem B (show i ∈ Iic k from hi))
    change B i ≤ c * R / 4
    linarith [(div_le_iff₀' hc).mp hu]

end BCF
end
end

/- BrownianCrystallineFlow.Drift -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}
variable {φ σ f : Field N} {J : Solver N} {g : Force N} {h : ℝ}

theorem closedFreeChoice (hσ : NormData σ) (hg : LocalForce σ g) (hj : IsSolver φ J)
    (hf : Continuous f) (w : Signal) (hh : 0 < h) (l : ℝ) :
    FreeChoice σ J g (fun x => f x - l) w h (closedPhase σ J g f w h l) := by
  have hfl : Continuous (fun x => f x - l) := hf.sub continuous_const
  have he : closedPhase σ J g (fun x => f x - l) w h 0 = closedPhase σ J g f w h l := by
    funext j
    induction j with
    | zero => simp only [closedPhase_zero, sub_nonpos]
    | succ j ih => rw [closedPhase_succ, closedPhase_succ, ih]
  rw [← he]
  exact (allowedEndpoints hσ hg hj hfl w hh).1.freeChoice

-- Compare the three updates starting from one phase. Only the current time
-- cell is used, so no bounds on the force beyond T are needed.
private theorem driftStep (hσ : NormData σ) (hg : Joint g) (hj : IsSolver φ J)
    (h₂ : CMNP.compare φ) (w : Signal) (hh : 0 < h) {G M T : ℝ}
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (j : ℕ) (ht : ((j : ℝ) + 1) * h ≤ T) (P : Set (X N)) :
    closedStep σ J 0 (fun t => w t + G * (t : ℝ)) h j P ⊆ closedStep σ J g w h j P ∧
    closedStep σ J g w h j P ⊆ closedStep σ J 0 (fun t => w t - G * (t : ℝ)) h j P := by
  by_cases hp : ProperPhase P
  · obtain ⟨_, hsize, hdiff⟩ := updateDataBounds hσ hg hb hh ht hp
    have hu : Lip (updateData σ g h j P) := by
      apply hσ.lip_of_bound (abs_nonneg (1 + M * h))
      exact fun x y => (hdiff x y).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (hσ.1 _))
    have hs := sd_lip hσ hp
    have hlo := hj.mono h₂ hh (hs.plus (-(G*h))) hu fun x => by
      linarith only [(abs_le.mp (hsize x)).1]
    have hhi := hj.mono h₂ hh hu (hs.plus (G*h)) fun x => by
      linarith only [(abs_le.mp (hsize x)).2]
    rw [hj.plus h₂ hh hs] at hlo hhi
    have hz : updateData σ 0 h j P = sd σ P := by
      funext x
      simp only [updateData, Pi.zero_apply, intervalIntegral.integral_zero, add_zero]
    have ha : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
    have hb' : 0 ≤ ((j : ℝ) + 1) * h :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hh.le
    have hcomp (x : X N) :
        update σ J 0 (fun t => w t - G * (t : ℝ)) h j P x ≤ update σ J g w h j P x ∧
        update σ J g w h j P x ≤ update σ J 0 (fun t => w t + G * (t : ℝ)) h j P x := by
      simp only [update_eq, hz, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb']
      constructor
      · linarith only [hlo x]
      · linarith only [hhi x]
    simp only [closedStep, ite_eq_left hp]
    exact ⟨fun x hx => (hcomp x).2.trans hx, fun x hx => (hcomp x).1.trans hx⟩
  · simp only [closedStep, ite_eq_right hp]
    exact ⟨Subset.refl _, Subset.refl _⟩

theorem driftBounds (hσ : NormData σ) (hg : Joint g) (hj : IsSolver φ J)
    (h₂ : CMNP.compare φ) (f : Field N) (w : Signal) (hh : 0 < h) {G M T : ℝ}
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (p : Y N) (ht : (p.2 : ℝ) ≤ T)
    (hminus : (levels σ J 0 f (fun t => w t - G * (t : ℝ)) h p).Nonempty ∧
      BddBelow (levels σ J 0 f (fun t => w t - G * (t : ℝ)) h p))
    (hmid : (levels σ J g f w h p).Nonempty ∧ BddBelow (levels σ J g f w h p))
    (hplus : (levels σ J 0 f (fun t => w t + G * (t : ℝ)) h p).Nonempty ∧
      BddBelow (levels σ J 0 f (fun t => w t + G * (t : ℝ)) h p)) :
    sInf (levels σ J 0 f (fun t => w t - G * (t : ℝ)) h p) ≤
      sInf (levels σ J g f w h p) ∧
    sInf (levels σ J g f w h p) ≤
      sInf (levels σ J 0 f (fun t => w t + G * (t : ℝ)) h p) := by
  let wPlus : Signal := fun t => w t + G * (t : ℝ)
  let wMinus : Signal := fun t => w t - G * (t : ℝ)
  have phases (l : ℝ) (j : ℕ) (htj : (j : ℝ) * h ≤ T) :
      closedPhase σ J 0 f wPlus h l j ⊆ closedPhase σ J g f w h l j ∧
      closedPhase σ J g f w h l j ⊆ closedPhase σ J 0 f wMinus h l j := by
    induction j with
    | zero =>
      simp only [closedPhase_zero]
      exact ⟨Subset.refl _, Subset.refl _⟩
    | succ j ih =>
      rw [Nat.cast_succ] at htj
      have hprev : (j : ℝ) * h ≤ T :=
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh.le).trans htj
      obtain ⟨hplus', hminus'⟩ := ih hprev
      obtain ⟨hup, hlow⟩ := driftStep hσ hg hj h₂ w hh hb j htj (closedPhase σ J g f w h l j)
      simp only [closedPhase_succ]
      exact ⟨(closedStep_mono hσ (localForce_zero σ) hj h₂ wPlus hh j hplus').trans hup,
        hlow.trans (closedStep_mono hσ (localForce_zero σ) hj h₂ wMinus hh j hminus')⟩
  have hfloor : (⌊(p.2 : ℝ) / h⌋₊ : ℝ) * h ≤ T :=
    ((le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg p.2.coe_nonneg hh.le))).trans ht
  exact ⟨csInf_le_csInf hminus.2 hmid.1 (fun l hl => (phases l _ hfloor).2 hl),
    csInf_le_csInf hmid.2 hplus.1 (fun l hl => (phases l _ hfloor).1 hl)⟩

end BCF
end
end

/- BrownianCrystallineFlow.Levels -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

variable {φ σ f : Field N} {J : Solver N} {g : Force N} {w : Signal}
    {h T G M c R : ℝ} {j k : ℕ}

def gridValue (σ : Field N) (J : Solver N) (g : Force N) (f : Field N)
    (w : Signal) (h : ℝ) (x : X N) (j : ℕ) : ℝ :=
  sInf {l | x ∈ closedPhase σ J g f w h l j}

theorem gridFinite (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h)
    (hf : Continuous f) (w : Signal) (x : X N) (k : ℕ) :
    {l | x ∈ closedPhase σ J g f w h l k}.Nonempty ∧
      BddBelow {l | x ∈ closedPhase σ J g f w h l k} := by
  obtain ⟨c,_,hc,_,hpol⟩ := polarComparison hφ hσ.polar_norm
  rw [hσ.bipolar_eq] at hpol
  obtain ⟨G,M,hG,hM,hb⟩ := hg.2 ((k:ℝ) * h + 1) (by positivity)
  obtain ⟨R,hR,hd⟩ := largeGridRadius hN hc hh w k (lt_add_one _).le G
  let W := {y | polar φ (y-x) ≤ R}
  have hw : IsCompact W := hφ.compactWulff x R
  obtain ⟨a,ha⟩ := hw.bddBelow_image hf.continuousOn
  obtain ⟨b,hb'⟩ := hw.bddAbove_image hf.continuousOn
  have hx : polar φ (x-x) ≤ R/4 := by
    rw [sub_self, (hφ.polar_norm.2.1 0).mpr rfl]
    positivity
  have H (l : ℝ) := twoPhasePersistence hN hφ hσ hj h₂ hg hh hc (fun u => (hpol u).1)
    hG hM hb x hR hd (closedFreeChoice hσ hg hj hf w hh l)
  refine ⟨⟨b, ?_⟩, a, ?_⟩
  · have hi (y : X N) (hy : y ∈ W) : y ∈ closedPhase σ J g f w h b 0 :=
      hb' (mem_image_of_mem f hy)
    change x ∈ closedPhase σ J g f w h b k
    simpa only [Nat.zero_add] using (H b).1 hi x hx
  · intro l hl
    by_contra! hlt
    have ho (y : X N) (hy : y ∈ W) : y ∉ closedPhase σ J g f w h l 0 :=
      fun hy' => hlt.not_ge (le_trans (ha (mem_image_of_mem f hy)) hy')
    have h := (H l).2 ho x hx
    rw [Nat.zero_add] at h
    exact h hl

theorem levelFinite (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h)
    (hf : Continuous f) (w : Signal) (p : Y N) :
    (levels σ J g f w h p).Nonempty ∧ BddBelow (levels σ J g f w h p) := by
  exact gridFinite hN hφ hσ hj h₂ hg hh hf w p.1 ⌊(p.2:ℝ) / h⌋₊

theorem gridSandwich (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h)
    (hf : Continuous f) (w : Signal) (x : X N) (k : ℕ) (l : ℝ) :
    (gridValue σ J g f w h x k < l → x ∈ closedPhase σ J g f w h l k) ∧
    (x ∈ closedPhase σ J g f w h l k → gridValue σ J g f w h x k ≤ l) := by
  obtain ⟨hne,hb⟩ := gridFinite hN hφ hσ hj h₂ hg hh hf w x k
  refine ⟨fun hlt => ?_, fun hmem => csInf_le hb hmem⟩
  obtain ⟨b,hm,hl⟩ := exists_lt_of_csInf_lt hne hlt
  exact phaseOrder hσ hg hj h₂ f w hh hl.le k hm

theorem rangeOnGrid (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h)
    (hc : 0 < c) (hcomp : ∀ y, c * polar φ y ≤ σ y) (hf : Continuous f)
    (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (x : X N) (hR : 0 < R) (hd : GridDuration N w h T G c R j k) {a b : ℝ}
    (hi : ∀ y, polar φ (y-x) ≤ R →
      a ≤ gridValue σ J g f w h y j ∧ gridValue σ J g f w h y j ≤ b) :
    ∀ y, polar φ (y-x) ≤ R/4 →
      a ≤ gridValue σ J g f w h y (j+k) ∧ gridValue σ J g f w h y (j+k) ≤ b := by
  intro y hy
  have H (l : ℝ) := twoPhasePersistence hN hφ hσ hj h₂ hg hh hc hcomp
    hG hM hb x hR hd (closedFreeChoice hσ hg hj hf w hh l)
  have S := gridSandwich hN hφ hσ hj h₂ hg hh hf w
  constructor
  · by_contra! hlt
    obtain ⟨l,hl,ha⟩ := exists_between hlt
    have ho (u : X N) (hu : polar φ (u-x) ≤ R) : u ∉ closedPhase σ J g f w h l j :=
      fun hm => ha.not_ge ((hi u hu).1.trans ((S u j l).2 hm))
    exact (H l).2 ho y hy ((S y (j+k) l).1 hl)
  · by_contra! hlt
    obtain ⟨l,hb',hl⟩ := exists_between hlt
    have hin (u : X N) (hu : polar φ (u-x) ≤ R) : u ∈ closedPhase σ J g f w h l j :=
      (S u j l).1 ((hi u hu).2.trans_lt hb')
    exact hl.not_ge ((S y (j+k) l).2 ((H l).1 hin y hy))

end BCF
end
end

/- BrownianCrystallineFlow.Range -/
section
open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ} {φ σ f : Field N} {J : Solver N} {g : Force N} {w : Signal}
    {c : ℝ} {U : Y N → ℝ}

-- Pick a sufficiently fine mesh containing the initial time exactly.
private theorem exists_aligned_mesh (s : ℝ≥0) {P : ℝ → Prop}
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, P h) :
    ∃ h : ℝ, 0 < h ∧ P h ∧ ∃ j : ℕ, (j : ℝ) * h = (s : ℝ) := by
  obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  change 0 < δ at hδ
  rcases s.coe_nonneg.eq_or_lt with hs | hs
  · refine ⟨δ / 2, half_pos hδ, hsmall ⟨half_pos hδ, half_lt_self hδ⟩, 0, ?_⟩
    rw [Nat.cast_zero, zero_mul, hs]
  · obtain ⟨j, hj⟩ := exists_nat_gt ((s : ℝ) / δ)
    have hjp := (div_pos hs hδ).trans hj
    have hh := div_pos hs hjp
    have hlt : (s : ℝ) / j < δ := (div_lt_iff₀ hjp).mpr ((div_lt_iff₀' hδ).mp hj)
    exact ⟨_, hh, hsmall ⟨hh, hlt⟩, j, mul_div_cancel₀ _ hjp.ne'⟩

-- The grid time immediately preceding t may coincide with the initial time.
private theorem range_grid_duration {h T G R : ℝ} {s a t : ℝ≥0} {j : ℕ}
    (hh : 0 < h) (hs : (j : ℝ) * h = (s : ℝ)) (hG : 0 ≤ G)
    (hT : (s : ℝ) + (a : ℝ) ≤ T) (ha : (a : ℝ) ≤ c * R ^ 2 / (64 * (N : ℝ)))
    (hw : ∀ v ∈ Icc s (s + a), G * (a : ℝ) + |w v - w s| ≤ c * R / 4)
    (ht : t ∈ Icc s (s + a)) :
    ∃ k : ℕ, ⌊(t : ℝ) / h⌋₊ = j + k ∧ GridDuration N w h T G c R j k := by
  have hst : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr ht.1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    (Nat.le_floor ((le_div_iff₀ hh).mpr (hs.trans_le hst)))
  have hend : ((j : ℝ) + (k : ℝ)) * h ≤ (s : ℝ) + (a : ℝ) := by
    have he := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg t.coe_nonneg hh.le))
    rw [hk, Nat.cast_add] at he
    exact he.trans (NNReal.coe_le_coe.mpr ht.2)
  have hka : (k : ℝ) * h ≤ (a : ℝ) := by
    rw [add_mul, hs] at hend
    exact (add_le_add_iff_left _).mp hend
  refine ⟨k, hk, hend.trans hT, hka.trans ha, fun i hi => ?_⟩
  have hia := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh.le).trans hka
  have hv : ((s : ℝ) + (i : ℝ) * h).toNNReal ∈ Icc s (s + a) := by
    have h₁ : (s : ℝ) ≤ (s : ℝ) + (i : ℝ) * h :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)
    have h₂ : (s : ℝ) + (i : ℝ) * h ≤ ((s + a : ℝ≥0) : ℝ) := add_le_add le_rfl hia
    simpa only [Real.toNNReal_coe, mem_Icc] using
      And.intro (Real.toNNReal_le_toNNReal h₁) (Real.toNNReal_le_toNNReal h₂)
  rw [add_mul, hs, Real.toNNReal_coe]
  exact (add_le_add (mul_le_mul_of_nonneg_left hia hG) le_rfl).trans (hw _ hv)

theorem rangePersists (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g)
    (hc : 0 < c) (hcomp : ∀ y, c * polar φ y ≤ σ y) (hf : Continuous f)
    (hu : HasLimit σ J g f w U) : RangeBound (polar φ) g σ w c U := by
  intro _ T G M _ hG hM hb x R hR s a _ hT ha hw l₁ l₂ hinit y hy t ht
  let K : Set (Y N) := ({z | polar φ (z - x) ≤ R} ×ˢ {s}) ∪ {(y, t)}
  have hK : IsCompact K :=
    ((hφ.compactWulff x R).prod isCompact_singleton).union isCompact_singleton
  have hconv := tendstoLocallyUniformly_iff_forall_isCompact.mp hu.2 K hK
  have hbound (ε : ℝ) (hε : 0 < ε) :
      l₁ ≤ U (y, t) + ε ∧ U (y, t) ≤ l₂ + ε := by
    obtain ⟨h, hh, hm, j, hs⟩ := exists_aligned_mesh s
      (Metric.tendstoUniformlyOn_iff.mp hconv _ (half_pos hε))
    have hj₀ : ⌊(s : ℝ) / h⌋₊ = j := by
      rw [← hs, mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
    obtain ⟨k, hk, hd⟩ := range_grid_duration hh hs hG hT ha hw ht
    have hi (z : X N) (hz : polar φ (z - x) ≤ R) :
        l₁ - ε / 2 ≤ gridValue σ J g f w h z j ∧ gridValue σ J g f w h z j ≤ l₂ + ε / 2 := by
      have hnear := hm (z, s) (Or.inl ⟨hz, rfl⟩)
      change dist (U (z, s)) (gridValue σ J g f w h z ⌊(s : ℝ) / h⌋₊) < ε / 2 at hnear
      rw [hj₀, Real.dist_eq, abs_lt] at hnear
      obtain ⟨hlo, hhi⟩ := hinit z hz
      constructor <;> linarith only [hnear.1, hnear.2, hlo, hhi]
    have hgrid := rangeOnGrid hN hφ hσ hj h₂ hg hh hc hcomp hf hG hM hb x hR hd hi y hy
    have hnear := hm (y, t) (Or.inr rfl)
    change dist (U (y, t)) (gridValue σ J g f w h y ⌊(t : ℝ) / h⌋₊) < ε / 2 at hnear
    rw [hk, Real.dist_eq, abs_lt] at hnear
    constructor <;> linarith only [hnear.1, hnear.2, hgrid.1, hgrid.2]
  exact ⟨le_of_forall_pos_le_add (fun ε hε => (hbound ε hε).1),
    le_of_forall_pos_le_add (fun ε hε => (hbound ε hε).2)⟩

end BCF
end
end

/- BrownianCrystallineFlow.FromMesh -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

def Mesh11 (φ ψ : Field N) (g : Force N) (E : Set (X N)) : Prop :=
  2 ≤ N → NormData φ → NormData ψ → LocalForce (polar ψ) g → Initial (polar ψ) E →
  CMNP.compare φ → CMNP.converges φ ψ →
    ∀ J, IsSolver φ J → ∀ w : PathSpace, GoodPath w →
      ∃ U : Y N → ℝ, HasLimit (polar ψ) J g (sd (polar ψ) E) w U ∧
        MeshStability (polar ψ) J g (sd (polar ψ) E) w U

theorem deterministic_of_mesh {φ ψ : Field N} {g : Force N} {E : Set (X N)}
    (hm : Mesh11 φ ψ g E) : Deterministic11 φ ψ g E := by
  intro hN hφ hψ hg he h₂ hcv J hj
  obtain ⟨S,_,hs,hS⟩ := existsContinuousFlow (hm hN hφ hψ hg he h₂ hcv J hj)
  have hσ := hψ.polar_norm
  have hf := (sd_lip hσ he.1).continuous
  obtain ⟨c,_,hc,_,hcomp⟩ := polarComparison hφ hψ
  refine ⟨S, hs, fun v _ h hh p => levelFinite hN hφ hσ hj h₂ hg hh hf v p,
    c, hc, fun y => (hcomp y).1, fun w hw => ?_⟩
  obtain ⟨hu,hmesh⟩ := hS w hw
  exact ⟨hu,hmesh,rangePersists hN hφ hσ hj h₂ hg hc (fun y => (hcomp y).1) hf hu⟩

theorem reduce11_of_mesh {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : ℝ≥0 → Ω → ℝ) (β : ℝ) (φ ψ : Field N)
    (g : Force N) (E : Set (X N)) (hm : Mesh11 φ ψ g E) (ha : Canonical11 φ ψ g E β) :
    Goal11 μ B β φ ψ g E := by
  exact reduce11 μ B β φ ψ g E (deterministic_of_mesh hm) ha

end BCF
end
end

/- BrownianCrystallineFlow.UniformMesh -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

def UniformSchemeControl (σ : Field N) (J : Solver N) (g : Force N) (f : Field N) : Prop :=
  ∀ (w : Signal), GoodPath w → ∀ v : ℕ → Signal, (∀ n, GoodPath (v n)) →
    TendstoLocallyUniformly v w atTop → ∀ K : Set (Y N), IsCompact K →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ h : ℝ, 0 < h → ∀ p ∈ K,
      dist (sInf (levels σ J g f w h p)) (sInf (levels σ J g f (v n) h p)) < ε

variable {σ f : Field N} {J : Solver N} {g : Force N} {w : Signal}

theorem continuousEvolution (hctrl : UniformSchemeControl σ J g f)
    (hpoly : ∀ p : Polynomial ℝ, ∃ U, HasLimit σ J g f (polyPath p) U)
    (hw : GoodPath w) : ∃ U, HasLimit σ J g f w U := by
  obtain ⟨q,hq⟩ := polynomialSignals hw
  choose V hV using fun n => hpoly (q n)
  let D (v : Signal) (h : ℝ) (p : Y N) := sInf (levels σ J g f v h p)
  have he (K : Set (Y N)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ K, dist (V n p) (D w h p) < ε := by
    filter_upwards [hctrl w hw _ (fun n => polyPath_good (q n)) hq K hK _ (half_pos hε)]
      with n hn
    have hc := tendstoLocallyUniformly_iff_forall_isCompact.mp (hV n).2 K hK
    filter_upwards [eventually_mem_nhdsWithin, Metric.tendstoUniformlyOn_iff.mp hc _ (half_pos hε)]
      with h hh hnear
    intro p hp
    have hd := hn h hh p hp
    rw [dist_comm] at hd
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hnear p hp) hd).trans_eq (add_halves ε))
  have hcauchy (K : Set (Y N)) (hK : IsCompact K) : UniformCauchySeqOn V atTop K := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨i,hi⟩ := eventually_atTop.1 (he K hK _ (half_pos hε))
    refine ⟨i, fun m hm n hn p hp => ?_⟩
    obtain ⟨h,hm',hn'⟩ := ((hi m hm).and (hi n hn)).exists
    have hd := hn' p hp
    rw [dist_comm] at hd
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hm' p hp) hd).trans_eq (add_halves ε))
  obtain ⟨U,hU⟩ := TauCeti.exists_forall_tendstoUniformlyOn_of_uniformCauchySeqOn
    (𝔖 := {K : Set (Y N) | IsCompact K}) hcauchy
  have hc : TendstoLocallyUniformly V U atTop :=
    tendstoLocallyUniformly_iff_forall_isCompact.mpr hU
  refine ⟨U,hc.continuous (Eventually.of_forall fun n => (hV n).1).frequently,
    tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K hK =>
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  obtain ⟨n,hu,hv⟩ := ((Metric.tendstoUniformlyOn_iff.mp (hU K hK) _ (half_pos hε)).and
    (he K hK _ (half_pos hε))).exists
  filter_upwards [hv] with h hh
  intro p hp
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hu p hp) (hh p hp)).trans_eq (add_halves ε))

theorem meshAndSignalLimit (hctrl : UniformSchemeControl σ J g f)
    (hw : GoodPath w) {U : Y N → ℝ} (hu : HasLimit σ J g f w U) :
    MeshStability σ J g f w U := by
  intro h v hh ht hv hvw
  have ht' : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hh⟩
  refine tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K hK =>
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hc := tendstoLocallyUniformly_iff_forall_isCompact.mp hu.2 K hK
  filter_upwards [ht'.eventually (Metric.tendstoUniformlyOn_iff.mp hc _ (half_pos hε)),
    hctrl w hw v hv hvw K hK _ (half_pos hε)] with n hn hc'
  intro p hp
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (hn p hp) (hc' (h n) (hh n) p hp)).trans_eq (add_halves ε))

end BCF
end
end

/- BrownianCrystallineFlow.LevelLaws -/
section
open MeasureTheory Set

noncomputable section
namespace BCF
variable {N : ℕ} {φ σ f f₁ f₂ : Field N} {J : Solver N} {g : Force N} {h : ℝ}

theorem levelOrder (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hle : f₁ ≤ f₂) (w : Signal) (p : Y N) :
    sInf (levels σ J g f₁ w h p) ≤ sInf (levels σ J g f₂ w h p) := by
  have hphase (l : ℝ) (j : ℕ) :
      closedPhase σ J g f₂ w h l j ⊆ closedPhase σ J g f₁ w h l j := by
    induction j with
    | zero =>
      rw [closedPhase_zero, closedPhase_zero]
      exact fun x hx => (hle x).trans hx
    | succ j ih =>
      rw [closedPhase_succ, closedPhase_succ]
      exact closedStep_mono hσ hg hj h₂ w hh j ih
  have h₁ := levelFinite hN hφ hσ hj h₂ hg hh hf₁ w p
  have h₂' := levelFinite hN hφ hσ hj h₂ hg hh hf₂ w p
  exact csInf_le_csInf h₁.2 h₂'.1 (fun l hl => hphase l _ hl)

theorem levelAdd (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h)
    (hf : Continuous f) (w : Signal) (c : ℝ) (p : Y N) :
    sInf (levels σ J g (fun x => f x + c) w h p) = sInf (levels σ J g f w h p) + c := by
  have hphase (l : ℝ) (j : ℕ) :
      closedPhase σ J g (fun x => f x + c) w h (l + c) j = closedPhase σ J g f w h l j := by
    induction j with
    | zero => simp only [closedPhase_zero, add_le_add_iff_right]
    | succ j ih => rw [closedPhase_succ, closedPhase_succ, ih]
  have himage : levels σ J g (fun x => f x + c) w h p =
      (OrderIso.addRight c) '' levels σ J g f w h p := by
    ext l
    obtain ⟨m, rfl⟩ := (OrderIso.addRight c).surjective l
    rw [(OrderIso.addRight c).injective.mem_set_image, OrderIso.addRight_apply]
    simp only [levels, mem_ofPred_eq, hphase]
  obtain ⟨hne, hb⟩ := levelFinite hN hφ hσ hj h₂ hg hh hf w p
  rw [himage, ← (OrderIso.addRight c).map_csInf' hne hb, OrderIso.addRight_apply]

theorem driftBounds_of_continuous (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h)
    (hf : Continuous f) (w : Signal) {G M T : ℝ}
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (p : Y N) (ht : (p.2 : ℝ) ≤ T) :
    sInf (levels σ J 0 f (fun t => w t - G * (t : ℝ)) h p) ≤
      sInf (levels σ J g f w h p) ∧
    sInf (levels σ J g f w h p) ≤
      sInf (levels σ J 0 f (fun t => w t + G * (t : ℝ)) h p) := by
  have hzero := levelFinite hN hφ hσ hj h₂ (localForce_zero σ) hh hf
  exact driftBounds hσ hg.1 hj h₂ f w hh hb p ht (hzero _ p)
    (levelFinite hN hφ hσ hj h₂ hg hh hf w p) (hzero _ p)

end BCF
end
end

/- BrownianCrystallineFlow.Signal -/
section
open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF

variable {N : ℕ} {σ φ f : Field N} {J : Solver N} {g : Force N} {w v : Signal}
    {h T G M D K : ℝ} {P Q : ℕ → Set (X N)} {j m : ℕ} {ω : ℝ → ℝ}

def weightedSignal (b : Signal) (h M : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (1 + M * h) ^ j *
    (b (((j + 1 : ℕ) : ℝ) * h).toNNReal - b ((j : ℝ) * h).toNNReal)

theorem signalGapStep (hσ : NormData σ) (hφ : NormData φ) (hJ : IsSolver φ J)
    (h₂ : CMNP.compare φ) (hg : Joint g) (hh : 0 < h) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hP : Steps σ J g w h P) (hQ : Steps σ J (-g) (-v) h Q)
    (hj : ((j : ℝ) + 1) * h ≤ T)
    (hD : (0 < D ∧ ∀ x ∈ P j, ∀ y ∈ Q j, D ≤ σ (x - y)) ∨
      (D = 0 ∧ Q j = (P j)ᶜ)) :
    ∀ x ∈ P (j + 1), ∀ y ∈ Q (j + 1),
      max (D + ((w - v) (((j : ℝ) + 1) * h).toNNReal - (w - v) ((j : ℝ) * h).toNNReal)) 0 /
        (1 + M * h) ≤ σ (x - y) := by
  intro x hx y hy
  -- If both phases survive the update, they were nonempty and disjoint.
  have prev {g' : Force N} {w' : Signal} {A : ℕ → Set (X N)}
      (hs : Steps σ J g' w' h A) (hn : (A (j+1)).Nonempty) : (A j).Nonempty := by
    by_contra he
    rw [(hs j).1 (fun hp => he hp.1)] at hn
    exact he hn
  obtain ⟨p, hp⟩ := prev hP ⟨x, hx⟩
  obtain ⟨q, hq⟩ := prev hQ ⟨y, hy⟩
  have dis (u : X N) (hu : u ∈ P j) (hv : u ∈ Q j) : False := by
    rcases hD with ⟨hd, hsep⟩ | ⟨_, he⟩
    · exact hd.not_ge ((hsep u hu u hv).trans_eq ((hσ.2.1 _).mpr (sub_self u)))
    · rw [he] at hv
      exact hv hu
  have hp' : ProperPhase (P j) := ⟨⟨p, hp⟩, q, fun hm => dis q hm hq⟩
  have hq' : ProperPhase (Q j) := ⟨⟨q, hq⟩, p, dis p hp⟩
  let a := (j : ℝ) * h
  let b := ((j : ℝ) + 1) * h
  let F : Field N := fun z => ∫ s in a..b, g z s
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hab : a < b := mul_lt_mul_of_pos_right (lt_add_one _) hh
  have hlen : b - a = h := by
    rw [show b = a + h by simp only [a, b, add_mul, one_mul], add_sub_cancel_left]
  have hF : ∀ u z, |F u - F z| ≤ M * h * σ (u-z) := by
    have H := (cellBounds hσ.continuous ((hσ.2.1 0).mpr rfl) hg hb ha hab.le hj).2.2
    rwa [hlen] at H
  have hneg : ∀ u z, |(-F) u - (-F) z| ≤ M * h * σ (u-z) := by
    intro u z
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm (F z)] using hF u z
  have hy' : update σ J (-g) (-v) h j (Q j) y ≤ 0 := ((hQ j).2 hq').2 hy
  have hs : J h (sd σ (Q j) + -F) y + -(v b.toNNReal - v a.toNNReal) ≤ 0 := by
    change J h (fun z => sd σ (Q j) z + -(∫ s in a..b, g z s)) y +
      -(v b.toNNReal - v a.toNNReal) ≤ 0
    simpa only [update, a, b, Pi.neg_apply, intervalIntegral.integral_neg,
      neg_sub_neg, neg_sub] using hy'
  have he : D + ((w - v) b.toNNReal - (w - v) a.toNNReal) =
      D + (w b.toNNReal - w a.toNNReal) + -(v b.toNNReal - v a.toNNReal) := by
    simp only [Pi.sub_apply]
    ring
  rw [he]
  exact gapStep hσ hφ hJ h₂ hh (mul_nonneg hM hh.le) hp' hq' hD hF hneg
    (fun z => by simp) x y (((hP j).2 hp').2 hx) hs

theorem signalGap (hσ : NormData σ) (hφ : NormData φ) (hJ : IsSolver φ J)
    (h₂ : CMNP.compare φ) (hg : Joint g) (hh : 0 < h) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hP : Steps σ J g w h P) (hQ : Steps σ J (-g) (-v) h Q)
    (hm : (m : ℝ) * h ≤ T)
    (hD : (0 < D ∧ ∀ x ∈ P 0, ∀ y ∈ Q 0, D ≤ σ (x - y)) ∨
      (D = 0 ∧ Q 0 = (P 0)ᶜ))
    (hpos : ∀ k, 0 < k → k ≤ m → 0 < D + weightedSignal (w - v) h M k) :
    ∀ x ∈ P m, ∀ y ∈ Q m,
      (D + weightedSignal (w - v) h M m) / (1 + M * h) ^ m ≤ σ (x - y) := by
  let b (i : ℕ) := (w - v) ((i : ℝ) * h).toNNReal
  let Valid (i : ℕ) (r : ℝ) := ∀ x ∈ P i, ∀ y ∈ Q i, r ≤ σ (x - y)
  have hμ : 1 ≤ 1 + M * h := le_add_of_nonneg_right (mul_nonneg hM hh.le)
  have hstart : 0 < D ∨ (D = 0 ∧ Q 0 = (P 0)ᶜ) := hD.imp_left And.left
  have hinit : Valid 0 D := by
    rcases hD with ⟨_, hs⟩ | ⟨rfl, _⟩
    · exact hs
    · exact fun _ _ _ _ => hσ.1 _
  refine gapIterateBound (Valid := Valid) (b := b) (m := m) hμ hstart hinit ?_ hpos
  intro i hi r hsep hguard
  have ht : ((i : ℝ) + 1) * h ≤ T := by
    rw [← Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh.le).trans hm
  have hd : (0 < r ∧ Valid i r) ∨ (r = 0 ∧ Q i = (P i)ᶜ) := by
    rcases hguard with hr | ⟨rfl, hs⟩
    · exact Or.inl ⟨hr, hsep⟩
    · exact Or.inr hs
  simpa only [Valid, b, Nat.cast_succ] using signalGapStep hσ hφ hJ h₂ hg hh hM hb hP hQ ht hd

theorem gridGapOrder (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h)
    (hf : Continuous f) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hm : (m : ℝ) * h ≤ T) {c : ℝ}
    (hD : (0 < D ∧ ∀ x y, σ (x - y) < D → f y - f x ≤ c) ∨ (D = 0 ∧ c = 0))
    (hpos : ∀ k, 0 < k → k ≤ m → 0 < D + weightedSignal (w - v) h M k)
    (x y : X N) (hxy : σ (x - y) < (D + weightedSignal (w - v) h M m) / (1 + M * h) ^ m) :
    gridValue σ J g f v h y m - gridValue σ J g f w h x m ≤ c := by
  by_contra! hlt
  obtain ⟨l, hl, hr⟩ := exists_between
    (show gridValue σ J g f w h x m < gridValue σ J g f v h y m - c by linarith)
  let A := closedPhase σ J g f w h l
  let B := closedPhase σ J g f v h (l + c)
  have hA : Steps σ J g w h A := closedSteps l
  have hB : Steps σ J (-g) (-v) h (fun i => (B i)ᶜ) :=
    ((closedFreeChoice hσ hg hj hf v hh (l + c)).complement
      (fun i hi => update_compl hσ hφ hg hj h₂ v hh i hi)).2.2
  have hs : (0 < D ∧ ∀ u ∈ A 0, ∀ z ∈ (B 0)ᶜ, D ≤ σ (u - z)) ∨
      (D = 0 ∧ (B 0)ᶜ = (A 0)ᶜ) := by
    rcases hD with ⟨hd, hsep⟩ | ⟨hd, hc⟩
    · refine Or.inl ⟨hd, fun u hu z hz => le_of_not_gt fun hdist => ?_⟩
      change f u ≤ l at hu
      change ¬ f z ≤ l + c at hz
      exact hz (by linarith [hsep u z hdist])
    · exact Or.inr ⟨hd, by simp only [A, B, closedPhase_zero, hc, add_zero]⟩
  have hx : x ∈ A m := (gridSandwich hN hφ hσ hj h₂ hg hh hf w x m l).1 hl
  have hy : y ∈ (B m)ᶜ := by
    intro hy
    have hu := (gridSandwich hN hφ hσ hj h₂ hg hh hf v y m (l + c)).2 hy
    linarith
  exact hxy.not_ge (signalGap hσ hφ hj h₂ hg.1 hh hM hb hA hB hm hs hpos x hx y hy)

theorem gridModulusOrder (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h)
    (hf : Continuous f) (hmono : Monotone ω) (hzero : ω 0 = 0)
    (hmod : ∀ x y, |f x - f y| ≤ ω (σ (x - y))) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hm : (m : ℝ) * h ≤ T) (hD : 0 ≤ D)
    (hpos : ∀ k, 0 < k → k ≤ m → 0 < D + weightedSignal (w - v) h M k)
    (x y : X N) (hxy : σ (x - y) < (D + weightedSignal (w - v) h M m) / (1 + M * h) ^ m) :
    gridValue σ J g f v h y m - gridValue σ J g f w h x m ≤ ω D := by
  refine gridGapOrder hN hφ hσ hj h₂ hg hh hf hM hb hm ?_ hpos x y hxy
  rcases hD.eq_or_lt with he | hd
  · exact Or.inr ⟨he.symm, he ▸ hzero⟩
  · exact Or.inl ⟨hd, fun u z huz =>
      (abs_sub_le_iff.mp (hmod u z)).2.trans (hmono huz.le)⟩

theorem signalEstimate (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g) (hh : 0 < h)
    (hf : Continuous f) (hω : Continuous ω) (hmono : Monotone ω) (hzero : ω 0 = 0)
    (hmod : ∀ x y, |f x - f y| ≤ ω (σ (x - y))) (hw : GoodPath w) (hv : GoodPath v)
    (hM : 0 ≤ M) (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hK : 0 ≤ K) (hclose : ∀ s : ℝ≥0, (s : ℝ) ≤ T → |w s - v s| ≤ K)
    (p : Y N) (ht : (p.2 : ℝ) ≤ T) :
    |sInf (levels σ J g f w h p) - sInf (levels σ J g f v h p)| ≤
      ω ((2 * Real.exp (M * T) - 1) * K) := by
  let m := ⌊(p.2 : ℝ) / h⌋₊
  let A := (2 * Real.exp (M * T) - 1) * K
  have hm : (m : ℝ) * h ≤ T :=
    ((le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg p.2.val_nonneg hh.le))).trans ht
  have hA : 0 ≤ A := by
    have he := Real.one_le_exp (mul_nonneg hM (p.2.val_nonneg.trans ht))
    exact mul_nonneg (by linarith) hK
  -- Let the initial separation decrease to the uniform bound on the weighted sum.
  have hlim : Tendsto ω (𝓝[>] A) (𝓝 (ω A)) := hω.continuousWithinAt
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  change A < r at hr
  have oneSide (u z : Signal) (h0 : u 0 = z 0)
      (hc : ∀ s : ℝ≥0, (s : ℝ) ≤ T → |u s - z s| ≤ K) :
      gridValue σ J g f z h p.1 m - gridValue σ J g f u h p.1 m ≤ ω r := by
    let b (i : ℕ) := (u - z) ((i : ℝ) * h).toNNReal
    have hb0 : b 0 = 0 := by simp [b, h0]
    have hpos (k : ℕ) (hk : k ≤ m) : 0 < r + weightedSignal (u - z) h M k := by
      have hkT := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le).trans hm
      have hbk (i : ℕ) (hi : i ≤ k) : |b i| ≤ K := by
        apply hc
        rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hh.le)]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh.le).trans hkT
      have he : |weightedSignal (u - z) h M k| ≤ A :=
        weightedIncrementExpBound hM hh hkT hb0 hbk
      linarith [(abs_le.mp he).1]
    refine gridModulusOrder (w := u) (v := z) hN hφ hσ hj h₂ hg hh hf hmono hzero hmod
      hM hb hm (hA.trans hr.le) (fun k _ hk => hpos k hk) p.1 p.1 ?_
    rw [sub_self, (hσ.2.1 0).mpr rfl]
    exact div_pos (hpos _ le_rfl) (pow_pos (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg hM hh.le)) m)
  refine abs_sub_le_iff.mpr ⟨oneSide v w (hv.2.trans hw.2.symm) ?_,
    oneSide w v (hw.2.trans hv.2.symm) hclose⟩
  intro s hs
  rw [abs_sub_comm]
  exact hclose s hs

end BCF
end
end

/- BrownianCrystallineFlow.SmoothSignal -/
section
open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

/-- The total force on the time interval used for a deterministic comparison. -/
def cutForce (g : Force N) (d : ℝ → ℝ) (T : ℝ) : Force N :=
  fun x => (Icc 0 T).indicator (fun t => g x t + d t)

theorem cutForce_global {σ : Field N} {g : Force N} {d : ℝ → ℝ} {T : ℝ}
    (hσ : NormData σ) (hg : LocalForce σ g) (hd : ContinuousOn d (Ici 0)) (hT : 0 < T) :
    Joint (cutForce g d T) ∧ ∃ G M : ℝ, 0 ≤ G ∧ 0 < M ∧
      ∀ᵐ t ∂(volume.restrict (Ioi 0)), Bounds σ (cutForce g d T) G M t := by
  constructor
  · let S : Set (X N × ℝ) := Prod.snd ⁻¹' Icc 0 T
    have hs : MeasurableSet S := measurableSet_Icc.preimage measurable_snd
    have hc : ContinuousOn (d ∘ Prod.snd) S :=
      hd.comp continuousOn_snd (fun _ ht => ht.1)
    have hj := hg.1
    unfold Joint at hj ⊢
    change AEMeasurable (S.indicator (Function.uncurry g + d ∘ Prod.snd)) _
    exact (aemeasurable_indicator_iff hs).mpr (hj.restrict.add (hc.aemeasurable hs))
  · obtain ⟨G, M, hG, hM, hb⟩ := hg.2 T hT
    have hc : ContinuousOn (fun t => |d t|) (Icc 0 T) := hd.abs.mono (fun _ ht => ht.1)
    obtain ⟨r, _, hr⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT.le⟩ hc
    have hG' := add_nonneg hG (abs_nonneg (d r))
    have hM' : 0 < M + 1 := add_pos_of_nonneg_of_pos hM zero_lt_one
    refine ⟨G + |d r|, M + 1, hG', hM', (ae_restrict_iff' measurableSet_Ioi).mpr ?_⟩
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hb] with t ht
    intro _
    by_cases h : t ∈ Icc 0 T
    · obtain ⟨hsize, hdiff⟩ := ht h
      simp only [Bounds, cutForce, indicator_of_mem h, add_sub_add_right_eq_sub]
      exact ⟨fun x => (abs_add_le _ _).trans (add_le_add (hsize x) (hr h)), fun x y =>
        (hdiff x y).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hσ.1 _))⟩
    · simp only [Bounds, cutForce, indicator_of_notMem h, sub_self, abs_zero]
      exact ⟨fun _ => hG', fun _ _ => mul_nonneg hM'.le (hσ.1 _)⟩

theorem cutForce_integral {σ : Field N} {g : Force N} {v d : ℝ → ℝ} {a b T : ℝ}
    (hσ : NormData σ) (hg : LocalForce σ g) (hd : ContinuousOn d (Ici 0))
    (hv : ∀ t ∈ Ici 0, HasDerivWithinAt v (d t) (Ici 0) t)
    (hT : 0 < T) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (x : X N) :
    (∫ s in a..b, cutForce g d T x s) = (∫ s in a..b, g x s) + (v b - v a) := by
  obtain ⟨_, _, _, _, hbnd⟩ := hg.2 T hT
  have hi := (cellBounds hσ.continuous ((hσ.2.1 0).mpr rfl) hg.1 hbnd ha hab hb).1 x
  have hsub : Icc a b ⊆ Ici 0 := fun _ ht => ha.trans ht.1
  have hdi : IntervalIntegrable d volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hd.mono hsub)
  have hc : ContinuousOn v (Ici 0) := fun t ht => (hv t ht).continuousWithinAt
  have hderiv (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt v (d t) t := by
    have ht' := ha.trans_lt ht.1
    exact (hv t ht'.le).hasDerivAt (Ici_mem_nhds ht')
  calc
    _ = ∫ s in a..b, g x s + d s := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro s hs
      exact indicator_of_mem (show s ∈ Icc 0 T from ⟨hsub hs, hs.2.trans hb⟩) _
    _ = _ := by
      rw [intervalIntegral.integral_add hi hdi,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hc.mono hsub) hderiv hdi]

private theorem closedStep_cutForce {φ σ : Field N} {J : Solver N} {g : Force N}
    {v d : ℝ → ℝ} {h T : ℝ} (hσ : NormData σ) (hj : IsSolver φ J) (h₂ : CMNP.compare φ)
    (hg : LocalForce σ g) (hd : ContinuousOn d (Ici 0))
    (hv : ∀ t ∈ Ici 0, HasDerivWithinAt v (d t) (Ici 0) t)
    (hT : 0 < T) (hh : 0 < h) (j : ℕ) (ht : ((j : ℝ) + 1) * h ≤ T) (P : Set (X N)) :
    closedStep σ J (cutForce g d T) (fun _ => 0) h j P =
      closedStep σ J g (fun t => v (t : ℝ) - v 0) h j P := by
  by_cases hp : ProperPhase P
  · have ha : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
    have hab : (j : ℝ) * h ≤ ((j : ℝ) + 1) * h :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh.le
    have hdata : updateData σ (cutForce g d T) h j P =
        fun x => updateData σ g h j P x + (v (((j : ℝ) + 1) * h) - v ((j : ℝ) * h)) := by
      funext x
      rw [updateData, updateData, cutForce_integral hσ hg hd hv hT ha hab ht, add_assoc]
    have hup (x : X N) : update σ J (cutForce g d T) (fun _ => 0) h j P x =
        update σ J g (fun t => v (t : ℝ) - v 0) h j P x := by
      rw [update_eq, update_eq, hdata, hj.plus h₂ hh (updateData_lip hσ hg hh j hp),
        sub_zero, add_zero, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ (ha.trans hab),
        sub_sub_sub_cancel_right]
    simp only [closedStep, ite_eq_left hp, hup]
  · simp only [closedStep, ite_eq_right hp]

theorem levels_cutForce {φ σ : Field N} {J : Solver N} {g : Force N} {v d : ℝ → ℝ} {h T : ℝ}
    (hσ : NormData σ) (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g)
    (hd : ContinuousOn d (Ici 0)) (hv : ∀ t ∈ Ici 0, HasDerivWithinAt v (d t) (Ici 0) t)
    (hT : 0 < T) (hh : 0 < h) (f : Field N) (p : Y N) (ht : (p.2 : ℝ) ≤ T) :
    levels σ J (cutForce g d T) f (fun _ => 0) h p =
      levels σ J g f (fun t => v (t : ℝ) - v 0) h p := by
  have phases (l : ℝ) (j : ℕ) (htj : (j : ℝ) * h ≤ T) :
      closedPhase σ J (cutForce g d T) f (fun _ => 0) h l j =
        closedPhase σ J g f (fun t => v (t : ℝ) - v 0) h l j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.cast_succ] at htj
      have hprev : (j : ℝ) * h ≤ T :=
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh.le).trans htj
      rw [closedPhase_succ, closedPhase_succ, ih hprev,
        closedStep_cutForce hσ hj h₂ hg hd hv hT hh j htj]
  have hfloor : (⌊(p.2 : ℝ) / h⌋₊ : ℝ) * h ≤ T :=
    ((le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg p.2.coe_nonneg hh.le))).trans ht
  ext l
  simp only [levels, mem_ofPred_eq, phases l _ hfloor]

theorem smoothSignalLimit {φ ψ f : Field N} {J : Solver N} {g : Force N} {v d : ℝ → ℝ}
    (hψ : NormData ψ) (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hcv : CMNP.converges φ ψ)
    (hg : LocalForce (polar ψ) g) (hf : UniformContinuous f) (hd : ContinuousOn d (Ici 0))
    (hv : ∀ t ∈ Ici 0, HasDerivWithinAt v (d t) (Ici 0) t) :
    ∃ U, HasLimit (polar ψ) J g f (fun t => v (t : ℝ) - v 0) U := by
  let F (h : ℝ) (p : Y N) := sInf (levels (polar ψ) J g f (fun t => v (t : ℝ) - v 0) h p)
  let U (p : Y N) := limUnder (𝓝[>] (0 : ℝ)) (fun h => F h p)
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have heq {T : ℝ} (hT : 0 < T) {h : ℝ} (hh : 0 < h) (p : Y N) (ht : (p.2 : ℝ) ≤ T) :
      sInf (levels (polar ψ) J (cutForce g d T) f (fun _ => 0) h p) = F h p :=
    congrArg sInf (levels_cutForce hψ.polar_norm hj h₂ hg hd hv hT hh f p ht)
  -- The pointwise limit selects compatible representatives for all time horizons.
  have localLimit (T : ℝ) (hT : 0 < T) :
      ∃ V, HasLimit (polar ψ) J (cutForce g d T) f (fun _ => 0) V ∧
        ∀ p : Y N, (p.2 : ℝ) ≤ T → U p = V p := by
    obtain ⟨joint, bounds⟩ := cutForce_global hψ.polar_norm hg hd hT
    obtain ⟨V, hV⟩ := hcv J hj _ joint bounds f hf
    refine ⟨V, hV, fun p ht => ?_⟩
    apply Tendsto.limUnder_eq
    refine (hV.2.tendsto_comp (x := p) hV.1.continuousAt tendsto_const_nhds).congr' ?_
    filter_upwards [hpos] with h hh
    exact heq hT hh p ht
  have htime : Continuous (fun p : Y N => (p.2 : ℝ)) :=
    NNReal.continuous_coe.comp continuous_snd
  refine ⟨U, continuous_iff_continuousAt.mpr fun p => ?_,
    tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K hK => ?_⟩
  · have hlt : (p.2 : ℝ) < (p.2 : ℝ) + 1 := lt_add_one _
    obtain ⟨V, hV, hu⟩ := localLimit _ (p.2.coe_nonneg.trans_lt hlt)
    apply hV.1.continuousAt.congr_of_eventuallyEq
    filter_upwards [(htime.tendsto p).eventually (eventually_lt_nhds hlt)] with q hq
    exact hu q hq.le
  · obtain ⟨B, hB⟩ := hK.bddAbove_image htime.continuousOn
    have hT : 0 < max B 1 := zero_lt_one.trans_le (le_max_right _ _)
    have ht (p : Y N) (hp : p ∈ K) : (p.2 : ℝ) ≤ max B 1 :=
      (hB (mem_image_of_mem _ hp)).trans (le_max_left _ _)
    obtain ⟨V, hV, hu⟩ := localLimit _ hT
    have hconv := tendstoLocallyUniformly_iff_forall_isCompact.mp hV.2 K hK
    refine (hconv.congr_right (g := U) (fun {p} hp => (hu p (ht p hp)).symm)).congr ?_
    filter_upwards [hpos] with h hh
    exact fun {p} hp => heq hT hh p (ht p hp)

theorem polynomialSignalLimit {φ ψ f : Field N} {J : Solver N} {g : Force N}
    (hψ : NormData ψ) (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hcv : CMNP.converges φ ψ)
    (hg : LocalForce (polar ψ) g) (hf : UniformContinuous f) (p : Polynomial ℝ) :
    ∃ U, HasLimit (polar ψ) J g f (polyPath p) U := by
  exact smoothSignalLimit (v := fun t => p.eval t) (d := fun t => p.derivative.eval t)
    hψ hj h₂ hcv hg hf p.derivative.continuous.continuousOn
    (fun t _ => (p.hasDerivAt t).hasDerivWithinAt)

end BCF
end
end

/- BrownianCrystallineFlow.Deterministic -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF
variable {N : ℕ}

variable {φ ψ σ f : Field N} {J : Solver N} {g : Force N} {ω : ℝ → ℝ}

theorem uniformSchemeControl (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g)
    (hf : Continuous f) (hω : Continuous ω) (hmono : Monotone ω) (hzero : ω 0 = 0)
    (hmod : ∀ x y, |f x - f y| ≤ ω (σ (x - y))) :
    UniformSchemeControl σ J g f := by
  intro w hw v hv hvw K hK ε hε
  have ht : Continuous (fun p : Y N => (p.2:ℝ)) := NNReal.continuous_coe.comp continuous_snd
  obtain ⟨B,hB⟩ := hK.bddAbove_image ht.continuousOn
  let T := max B 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right B 1)
  obtain ⟨G,M,_,hM,hb⟩ := hg.2 T hT
  let A := 2 * Real.exp (M*T) - 1
  have hc : Continuous (fun s : ℝ => ω (A*s)) := hω.comp (continuous_const.mul continuous_id)
  have he : Tendsto (fun s : ℝ => ω (A*s)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,hzero] using
      (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨δ,hδ,heδ⟩ := (eventually_mem_nhdsWithin.and (he.eventually (gt_mem_nhds hε))).exists
  change 0 < δ at hδ
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp hvw (Icc 0 T.toNNReal) isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hn
  intro h hh p hp
  have hclose (s : ℝ≥0) (hs : (s:ℝ) ≤ T) : |w s - v n s| ≤ δ := by
    have hs' : s ≤ T.toNNReal := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hs
    rw [← Real.dist_eq]
    exact (hn s ⟨bot_le,hs'⟩).le
  have ht' : (p.2:ℝ) ≤ T := (hB (mem_image_of_mem _ hp)).trans (le_max_left _ _)
  rw [Real.dist_eq]
  exact (signalEstimate hN hφ hσ hj h₂ hg hh hf hω hmono hzero hmod hw (hv n) hM hb
    hδ.le hclose p ht').trans_lt heδ

theorem meshForModulus (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hcv : CMNP.converges φ ψ)
    (hg : LocalForce (polar ψ) g) (hf : UniformContinuous f)
    (hω : Continuous ω) (hmono : Monotone ω) (hzero : ω 0 = 0)
    (hmod : ∀ x y, |f x - f y| ≤ ω (polar ψ (x - y))) {w : Signal} (hw : GoodPath w) :
    ∃ U, HasLimit (polar ψ) J g f w U ∧ MeshStability (polar ψ) J g f w U := by
  have hctrl := uniformSchemeControl hN hφ hψ.polar_norm hj h₂ hg hf.continuous
    hω hmono hzero hmod
  obtain ⟨U,hu⟩ := continuousEvolution hctrl (polynomialSignalLimit hψ hj h₂ hcv hg hf) hw
  exact ⟨U,hu,meshAndSignalLimit hctrl hw hu⟩

theorem mesh11 (φ ψ : Field N) (g : Force N) (E : Set (X N)) :
    Mesh11 φ ψ g E := by
  intro hN hφ hψ hg he h₂ hcv J hj w hw
  have hσ := hψ.polar_norm
  obtain ⟨_,hl⟩ := sd_lip hσ he.1
  exact meshForModulus (ω := id) hN hφ hψ hj h₂ hcv hg hl.uniformContinuous
    continuous_id monotone_id rfl (sd_lipschitz hσ hσ.continuous he.1) hw

theorem deterministic11 (φ ψ : Field N) (g : Force N) (E : Set (X N)) :
    Deterministic11 φ ψ g E := by
  exact deterministic_of_mesh (mesh11 φ ψ g E)

end BCF
end
end

/- BrownianCrystallineFlow.InitialExcursion -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

variable {φ σ f : Field N} {J : Solver N} {g : Force N} {w v : Signal}
    {G M T c C a d b L K r h : ℝ} {m : ℕ}

theorem excursionParameters (hN : 2 ≤ N) (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) :
    ∃ b L K : ℝ, 0 < b ∧ 16 * (N:ℝ) = c * b^2 ∧ 1 ≤ L ∧ C*b+4 ≤ a*L ∧ L+2 < K := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_two.trans_le hN)
  let b := Real.sqrt (16*(N:ℝ)/c)
  let L := 1 + (C*b+4)/a
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  refine ⟨b, L, L+3, hb, ?_, ?_, ?_, by linarith⟩
  · rw [show b^2 = 16*(N:ℝ)/c from Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hc.ne']
  · exact le_add_of_nonneg_right (by positivity)
  · unfold L
    rw [mul_add, mul_one, mul_div_cancel₀ _ ha.ne']
    exact le_add_of_nonneg_left ha.le

theorem excursionCost (hr : 0 < r) (hK : 0 < K) (hG : 0 ≤ G) (hg : G*r ≤ 1)
    (hw : ∀ s : ℝ≥0, (s:ℝ) ≤ r^2 → K*(s:ℝ)/r - r ≤ w s)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ r^2) :
    r + K*t/r ≤ 3*r + w t.toNNReal - G*t := by
  have h := hw t.toNNReal (by rwa [Real.coe_toNNReal _ ht])
  rw [Real.coe_toNNReal _ ht] at h
  have he : G*t ≤ r := calc
    G*t ≤ G*r^2 := mul_le_mul_of_nonneg_left ht' hG
    _ = (G*r)*r := by ring
    _ ≤ r := mul_le_of_le_one_left hr.le hg
  -- The lower bound is positive at every prefix, including the initial node.
  have hprefix : 0 < r + K*t/r := by positivity
  exact (max_eq_right hprefix.le).ge.trans (max_le
    (by linarith only [hprefix,h,he]) (by linarith only [h,he]))

theorem initialExcursionGap (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g)
    (hG : 0 ≤ G) (hM : 0 ≤ M) (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hc : 0 < c) (hC : 0 < C) (hcomp : ∀ y, c * polar φ y ≤ σ y ∧ σ y ≤ C * polar φ y)
    (hb₀ : 0 < b) (hscale : 16 * (N:ℝ) = c * b^2)
    (hL : 1 ≤ L) (hlarge : C*b+4 ≤ a*L) (hK : L+2 < K)
    (hf : Continuous f) (hlip : ∀ x y, |f x - f y| ≤ σ (x-y))
    (hr : 0 < r) (hrT : r^2 ≤ T) (hrG : G*r ≤ 1)
    (hpor : ∀ x, ∃ z, σ (z-x) ≤ L*r ∧ a*(L*r) ≤ |f z|)
    (hw₀ : w 0 = 0) (hv₀ : v 0 = 0)
    (hw : ∀ s : ℝ≥0, (s:ℝ) ≤ r^2 → K*(s:ℝ)/r - r ≤ w s)
    (hv : ∀ s : ℝ≥0, (s:ℝ) ≤ r^2 → K*(s:ℝ)/r - r ≤ -v s)
    (hh : 0 < h) (hm : (m:ℝ)*h = r^2) :
    ∀ x ∈ closedPhase σ J g f w h r m, ∀ y ∈ (closedPhase σ J g f v h (-r) m)ᶜ,
      r ≤ σ (x-y) := by
  intro x hx y hy
  obtain ⟨z,hzx,hz⟩ := hpor x
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_two.trans_le hN)
  have hK' : 0 < K := by linarith only [hL,hK]
  have hsym (u v : X N) : σ (u-v) = σ (v-u) := by
    simpa only [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] using
      hσ.2.2.1 (-1) (v-u)
  have htri (u v : X N) : σ (u-z) ≤ σ (u-v) + σ (v-z) := by
    simpa only [sub_add_sub_cancel] using hσ.2.2.2 (u-v) (v-z)
  let Q := closedPhase σ J 0 (fun u => polar φ (u-z)) 0 h (b*r)
  have hQ : Steps σ J 0 0 h Q := closedSteps _
  have hbudget : (m:ℝ)*h ≤ c*(2*(b*r))^2 / (64*(N:ℝ)) := by
    rw [hm, le_div_iff₀ (by positivity : 0 < 64*(N:ℝ))]
    exact le_of_eq (by linear_combination 4*r^2*hscale)
  have hball : z ∈ Q m := by
    apply ballSurvives hN hφ hσ hj h₂ hh hc (fun u => (hcomp u).1)
      z (by positivity : 0 < 2*(b*r)) hQ _ m hbudget
    · rw [sub_self, (hφ.polar_norm.2.1 0).mpr rfl]
      positivity
    · intro u hu
      change polar φ (u-z) ≤ b*r
      linarith only [hu]
  have hsep (u : X N) (hu : a*(L*r) - r ≤ |f u - f z|) (p : X N) (hp : p ∈ Q 0) :
      3*r ≤ σ (u-p) := by
    change polar φ (p-z) ≤ b*r at hp
    have hu' := hu.trans ((hlip u z).trans (htri u p))
    have hp' := (hcomp (p-z)).2.trans (mul_le_mul_of_nonneg_left hp hC.le)
    linarith only [hu', hp', mul_le_mul_of_nonneg_right hlarge hr.le]
  have ht (i : ℕ) (hi : i ≤ m) : (i:ℝ)*h ≤ r^2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh.le).trans_eq hm
  have hcst (ξ : Signal) (hξ : ∀ s : ℝ≥0, (s:ℝ) ≤ r^2 → K*(s:ℝ)/r-r ≤ ξ s)
      (i : ℕ) (hi : i ≤ m) :
      0 < 3*r + ξ ((i:ℝ)*h).toNNReal - G*((i:ℝ)*h) :=
    lt_of_lt_of_le (by positivity)
      (excursionCost hr hK' hG hrG hξ (by positivity) (ht i hi))
  have hend (ξ : Signal) (hξ : ∀ s : ℝ≥0, (s:ℝ) ≤ r^2 → K*(s:ℝ)/r-r ≤ ξ s) :
      (L+1)*r < 3*r + ξ ((m:ℝ)*h).toNNReal - G*((m:ℝ)*h) := by
    refine lt_of_lt_of_le ?_ (excursionCost hr hK' hG hrG hξ (by positivity) (ht m le_rfl))
    rw [hm, show K*r^2/r = K*r by field_simp]
    linarith only [mul_lt_mul_of_pos_right hK hr,hr]
  have hT : ((0:ℕ)+(m:ℝ))*h ≤ T := by simpa only [Nat.cast_zero, zero_add,hm] using hrT
  have hD : 0 < 3*r := by positivity
  rcases le_total 0 (f z) with hz'|hz'
  · rw [abs_of_nonneg hz'] at hz
    have hu (u : X N) (hu : u ∈ closedPhase σ J g f w h r 0) : a*(L*r)-r ≤ |f u - f z| := by
      change f u ≤ r at hu
      linarith only [hz,hu,neg_le_abs (f u-f z)]
    have hp := ballComparison (j := 0) (k := m) hσ hφ hj h₂ hg.1 hh hG hM hb
      (closedSteps (σ := σ) (J := J) (g := g) (f := f) (w := w) r) hQ hT hD
      (fun u h => hsep u (hu u h)) (by
        intro i hi
        simpa only [Nat.cast_zero,zero_add,zero_mul,Real.toNNReal_zero,hw₀,sub_zero]
          using hcst w hw i hi) x (by simpa only [Nat.zero_add] using hx) z hball
    simp only [Nat.cast_zero,zero_add,zero_mul,Real.toNNReal_zero,hw₀,sub_zero,hsym x z] at hp
    exfalso
    linarith only [hend w hw,hp,hzx,hr]
  · rw [abs_of_nonpos hz'] at hz
    have hu (u : X N) (hu : u ∈ (closedPhase σ J g f v h (-r) 0)ᶜ) : a*(L*r)-r ≤ |f u - f z| := by
      change ¬ f u ≤ -r at hu
      linarith only [hz,lt_of_not_ge hu,le_abs_self (f u-f z)]
    have hv' : ∀ s : ℝ≥0, (s:ℝ) ≤ r^2 → K*(s:ℝ)/r-r ≤ (-v) s := hv
    have hp := FreeChoice.ballComparison_compl (j := 0) (k := m) hσ hφ hj h₂ hg hh hG hM hb
      (closedFreeChoice hσ hg hj hf v hh (-r)) hQ hT hD
      (fun u h => hsep u (hu u h)) (by
        intro i hi
        simpa only [Nat.cast_zero,zero_add,zero_mul,Real.toNNReal_zero,hv₀,sub_zero,
          Pi.neg_apply,sub_eq_add_neg, neg_zero, add_zero] using hcst (-v) hv' i hi)
      y (by simpa only [Nat.zero_add] using hy) z hball
    simp only [Nat.cast_zero,zero_add,zero_mul,Real.toNNReal_zero,hv₀,sub_zero] at hp
    have hvend := hend (-v) hv'
    simp only [Pi.neg_apply] at hvend
    have hzy := htri y x
    rw [hsym y x,hsym x z] at hzy
    linarith only [hp,hvend,hzy,hzx]

end BCF
end
end

/- BrownianCrystallineFlow.Excursions -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

variable {φ σ f : Field N} {J : Solver N} {g : Force N} {w v : Signal}
    {G M T c C a b L K r h : ℝ} {m : ℕ}

theorem propagateExcursionGap (hφ : NormData φ) (hσ : NormData σ) (hj : IsSolver φ J)
    (h₂ : CMNP.compare φ) (hg : Joint g) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    {P Q : ℕ → Set (X N)} (hP : Steps σ J g w h P) (hQ : Steps σ J (-g) (-v) h Q)
    (hh : 0 < h) (hr : 0 < r) (hm : (m:ℝ)*h = r^2)
    (hgap : ∀ x ∈ P m, ∀ y ∈ Q m, r ≤ σ (x-y))
    (hsync : ∀ s : ℝ≥0, r^2 ≤ (s:ℝ) → (s:ℝ) ≤ T →
      w s - w (r^2).toNNReal = v s - v (r^2).toNNReal)
    (t : ℝ≥0) (ht : r^2 ≤ (t:ℝ)) (htT : (t:ℝ) ≤ T) :
    ∀ x ∈ P ⌊(t:ℝ)/h⌋₊, ∀ y ∈ Q ⌊(t:ℝ)/h⌋₊,
      r * Real.exp (-(M*((t:ℝ)-r^2))) ≤ σ (x-y) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le
    (Nat.le_floor ((le_div_iff₀ hh).mpr (hm.trans_le ht)))
  have ht' : ((m+k:ℕ):ℝ)*h ≤ (t:ℝ) := by
    rw [← hk]
    exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg t.coe_nonneg hh.le))
  have hμ : 0 < 1+M*h := by positivity
  have hjtime (i : ℕ) (hi : i ≤ k) : ((m+i:ℕ):ℝ)*h ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_left hi m)) hh.le).trans
      (ht'.trans htT)
  have he (i : ℕ) (hi : i ≤ k) :
      (w-v) (((m+i:ℕ):ℝ)*h).toNNReal = w (r^2).toNNReal - v (r^2).toNNReal := by
    have hl : r^2 ≤ ((m+i:ℕ):ℝ)*h := by
      rw [← hm]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right m i)) hh.le
    have hc := Real.coe_toNNReal _ ((sq_nonneg r).trans hl)
    have heq := hsync _ (hl.trans_eq hc.symm) (hc.trans_le (hjtime _ hi))
    rw [Pi.sub_apply]
    linarith only [heq]
  have hiter (i : ℕ) (hi : i ≤ k) : ∀ x ∈ P (m+i), ∀ y ∈ Q (m+i),
      r / (1 + M*h)^i ≤ σ (x-y) := by
    induction i with
    | zero => simpa only [Nat.add_zero, pow_zero, div_one] using hgap
    | succ i ih =>
      have hi' := (Nat.le_succ i).trans hi
      have hnext := hjtime _ hi
      rw [Nat.add_succ, Nat.cast_succ] at hnext
      have hp : 0 < r / (1+M*h)^i := div_pos hr (pow_pos hμ i)
      have hs := signalGapStep (j := m+i) hσ hφ hj h₂ hg hh hM hb hP hQ hnext
        (Or.inl ⟨hp,ih hi'⟩)
      have he' := he _ hi
      rw [Nat.add_succ, Nat.cast_succ] at he'
      rw [he', he i hi', sub_self, add_zero, max_eq_left hp.le] at hs
      rw [Nat.add_succ, pow_succ, ← div_div]
      exact hs
  have hlen : (k:ℝ)*h ≤ (t:ℝ)-r^2 := by
    rw [Nat.cast_add, add_mul, hm] at ht'
    exact le_sub_iff_add_le'.mpr ht'
  have hexp := discreteGrowthBound hM hh hlen
  rw [hk, Real.exp_neg, ← div_eq_mul_inv]
  intro x hx y hy
  exact (div_le_div_of_nonneg_left hr.le (pow_pos hμ k) hexp).trans (hiter k le_rfl x hx y hy)

theorem twoExcursions (hN : 2 ≤ N) (hφ : NormData φ) (hσ : NormData σ)
    (hj : IsSolver φ J) (h₂ : CMNP.compare φ) (hg : LocalForce σ g)
    (hG : 0 ≤ G) (hM : 0 ≤ M) (hb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t)
    (hc : 0 < c) (hC : 0 < C) (hcomp : ∀ y, c * polar φ y ≤ σ y ∧ σ y ≤ C * polar φ y)
    (hb₀ : 0 < b) (hscale : 16 * (N:ℝ) = c * b^2)
    (hL : 1 ≤ L) (hlarge : C*b+4 ≤ a*L) (hK : L+2 < K)
    (hf : Continuous f) (hlip : ∀ x y, |f x - f y| ≤ σ (x-y))
    (hr : 0 < r) (hrT : r^2 ≤ T) (hrG : G*r ≤ 1)
    (hpor : ∀ x, ∃ z, σ (z-x) ≤ L*r ∧ a*(L*r) ≤ |f z|)
    (hw₀ : GoodPath w) (hv₀ : GoodPath v)
    (hw : ∀ s : ℝ≥0, (s:ℝ) ≤ r^2 → |w s - K*(s:ℝ)/r| ≤ r)
    (hv : ∀ s : ℝ≥0, (s:ℝ) ≤ r^2 → |v s + K*(s:ℝ)/r| ≤ r)
    (hsync : ∀ s : ℝ≥0, r^2 ≤ (s:ℝ) → (s:ℝ) ≤ T →
      w s - w (r^2).toNNReal = v s - v (r^2).toNNReal)
    {U V : Y N → ℝ} (hu : HasLimit σ J g f w U) (hz : HasLimit σ J g f v V)
    (t : ℝ≥0) (ht : r^2 ≤ (t:ℝ)) (htT : (t:ℝ) ≤ T)
    (x y : X N) (hx : U (x,t) ≤ 0) (hy : 0 ≤ V (y,t)) :
    r * Real.exp (-(M*((t:ℝ)-r^2))) ≤ σ (x-y) := by
  have hpos : 0 < r^2 := sq_pos_of_pos hr
  let step (m : ℕ) := r^2 / (m:ℝ)
  have htend : Tendsto step atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_natCast_atTop_atTop.const_div_atTop _, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact div_pos hpos (Nat.cast_pos.mpr hm)
  have hu' := hu.2.tendsto_comp (x := (x,t)) hu.1.continuousAt tendsto_const_nhds
  have hz' := hz.2.tendsto_comp (x := (y,t)) hz.1.continuousAt tendsto_const_nhds
  have hp := hu'.eventually (gt_mem_nhds (hx.trans_lt hr))
  have hq := hz'.eventually (lt_mem_nhds ((neg_lt_zero.mpr hr).trans_le hy))
  obtain ⟨m,hm,hx',hy'⟩ := ((eventually_gt_atTop (0:ℕ)).and (htend.eventually (hp.and hq))).exists
  have hh : 0 < step m := div_pos hpos (Nat.cast_pos.mpr hm)
  have he : (m:ℝ) * step m = r^2 := mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne'
  have hg₀ := initialExcursionGap (w := w) (v := v) hN hφ hσ hj h₂ hg hG hM hb hc hC hcomp
    hb₀ hscale hL hlarge hK hf hlip hr hrT hrG hpor hw₀.2 hv₀.2
    (fun s hs => by linarith only [(abs_le.mp (hw s hs)).1])
    (fun s hs => by linarith only [(abs_le.mp (hv s hs)).2]) hh he
  have hP := (closedFreeChoice hσ hg hj hf w hh r).2.2
  have hQ := ((closedFreeChoice hσ hg hj hf v hh (-r)).complement
    (fun i hi => update_compl hσ hφ hg hj h₂ v hh i hi)).2.2
  refine propagateExcursionGap hφ hσ hj h₂ hg.1 hM hb hP hQ hh hr he hg₀ hsync t ht htT
    x ?_ y ?_
  · exact (gridSandwich hN hφ hσ hj h₂ hg hh hf w x ⌊(t:ℝ)/step m⌋₊ r).1 hx'
  · intro hy''
    exact (not_le_of_gt hy') ((gridSandwich hN hφ hσ hj h₂ hg hh hf v y
      ⌊(t:ℝ)/step m⌋₊ (-r)).2 hy'')

end BCF
end
end

/- BrownianCrystallineFlow.Probability.Tubes -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology Matrix

noncomputable section
namespace BCF

def linearTube (β K : ℝ) (r : ℝ≥0) : Set C(ℝ≥0, ℝ) :=
  {w | ∀ s ∈ Set.Icc 0 (r^2), |β * w s - K * (s : ℝ) / (r : ℝ)| ≤ (r : ℝ)}

theorem measurableSet_linearTube (β K : ℝ) (r : ℝ≥0) :
    MeasurableSet (linearTube β K r) := by
  simp only [linearTube, Set.ofPred_forall]
  refine (isClosed_biInter fun s _ => ?_).measurableSet
  exact isClosed_le (by fun_prop) continuous_const

private def normalizedDifference (w : Fin 2 → C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  Real.sqrt (1 / 2) • (w 0 - w 1)

private lemma map_normalizedDifference :
    (Measure.pi (fun _ : Fin 2 => wienerMeasure)).map normalizedDifference =
      wienerMeasure := by
  let c : ℝ := Real.sqrt (1 / 2)
  let A : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ j => if j = 0 then c else -c
  have hA : A * Aᵀ = 1 := by
    ext i k
    cases i
    cases k
    have hc : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    nlinarith
  have hV := TauCeti.Probability.isPreBrownianVector_pi
    (Ω₀ := fun _ : Fin 2 => C(ℝ≥0, ℝ)) (P₀ := fun _ => wienerMeasure)
    (B₀ := fun _ t w => w t) (fun _ => isPreBrownianReal_eval_wienerMeasure)
  have hB := (hV.mulVec_of_mul_transpose_eq_one hA).isPreBrownianReal ()
  apply IsPreBrownianReal.map_eq_wienerMeasure
  have heq : (fun t w => normalizedDifference w t) =
      fun t (w : Fin 2 → C(ℝ≥0, ℝ)) => (A *ᵥ fun i => w i t) () := by
    funext t w
    change c * (w 0 t - w 1 t) = _
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [heq]
  exact hB

private lemma normalizedDifference_bridge (w : Fin 2 → C(ℝ≥0, ℝ)) :
    standardBrownianBridgePath (normalizedDifference w) = Real.sqrt (1 / 2) •
      (standardBrownianBridgePath (w 0) - standardBrownianBridgePath (w 1)) := by
  ext t
  simp [standardBrownianBridgePath_apply, brownianBridge_apply, normalizedDifference]
  ring

private lemma indep_bridge_endpoint :
    IndepFun standardBrownianBridgePath (fun w : C(ℝ≥0, ℝ) => w 1) wienerMeasure := by
  let F := fun (w : C(ℝ≥0, ℝ)) (t : Iic (1 : ℝ≥0)) =>
    brownianBridge (fun s (v : C(ℝ≥0, ℝ)) => v s) 1 t w
  have hI : IndepFun F (fun w => w 1) wienerMeasure :=
    isPreBrownianReal_eval_wienerMeasure.indepFun_brownianBridge 1
  have hF : Measurable[MeasurableSpace.comap F inferInstance] F :=
    Measurable.of_comap_le le_rfl
  have hZ : Measurable[MeasurableSpace.comap F inferInstance] standardBrownianBridgePath := by
    let : MeasurableSpace C(ℝ≥0, ℝ) := MeasurableSpace.comap F inferInstance
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    let u : Iic (1 : ℝ≥0) :=
      ⟨unitInterval.toNNReal t, NNReal.coe_le_one.mp (unitInterval.le_one t)⟩
    simp only [standardBrownianBridgePath_apply]
    exact (measurable_pi_apply u).comp hF
  exact indep_of_indep_of_le_left hI hZ.comap_le

private lemma bridge_small_ball {ε : ℝ} (hε : 0 < ε) :
    0 < wienerMeasure (standardBrownianBridgePath ⁻¹' Metric.ball 0 ε) := by
  obtain ⟨z, hz⟩ :=
    Measure.nonempty_support (IsProbabilityMeasure.ne_zero standardBrownianBridgeMeasure)
  let D := standardBrownianBridgePath ⁻¹' Metric.ball z (ε / 2)
  have hD : 0 < wienerMeasure D := by
    have h := (Measure.mem_support_iff_forall _).mp hz _
      (Metric.ball_mem_nhds z (half_pos hε))
    rwa [← hasLaw_standardBrownianBridgePath.map_eq, Measure.map_apply
      measurable_standardBrownianBridgePath Metric.isOpen_ball.measurableSet] at h
  have hP : 0 < (Measure.pi (fun _ : Fin 2 => wienerMeasure))
      (univ.pi (fun _ => D)) := by
    rw [Measure.pi_pi, Fin.prod_univ_two]
    exact ENNReal.mul_pos hD.ne' hD.ne'
  have hY : Measurable normalizedDifference := by
    unfold normalizedDifference
    fun_prop
  have hZ := measurable_standardBrownianBridgePath
    (Metric.isOpen_ball (x := (0 : C(unitInterval, ℝ))) (ε := ε)).measurableSet
  rw [← map_normalizedDifference, Measure.map_apply hY hZ]
  refine hP.trans_le (measure_mono ?_)
  intro w hw
  have hdist (i : Fin 2) : dist (standardBrownianBridgePath (w i)) z < ε / 2 :=
    Metric.mem_ball.mp (Set.mem_pi.mp hw i (mem_univ i))
  have hd := (dist_triangle_right _ _ z).trans_lt (add_lt_add (hdist 0) (hdist 1))
  rw [add_halves] at hd
  change standardBrownianBridgePath (normalizedDifference w) ∈ Metric.ball 0 ε
  rw [Metric.mem_ball, dist_zero_right, normalizedDifference_bridge, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg (Real.sqrt_le_one.mpr (by norm_num))).trans_lt hd

private lemma unit_linearTube_pos {β : ℝ} (hβ : 0 < β) (K : ℝ) :
    0 < wienerMeasure (linearTube β K 1) := by
  let U := {x : ℝ | |β * x - K| < 1 / 2}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hmem : K / β ∈ U := by
    simp [U, mul_div_cancel₀ _ hβ.ne']
  have hsupp : K / β ∈ (gaussianReal 0 1).support := by
    simp [TauCeti.Probability.support_gaussianReal]
  have hP : 0 < wienerMeasure ((fun w : C(ℝ≥0, ℝ) => w 1) ⁻¹' U) := by
    have hg := (Measure.mem_support_iff_forall _).mp hsupp _ (hU.mem_nhds hmem)
    rwa [← (hasLaw_eval_wienerMeasure 1).map_eq, Measure.map_apply
      (ContinuousMap.measurable_eval 1) hU.measurableSet] at hg
  let ε := (1 / 2) / β
  have hε : 0 < ε := by
    unfold ε
    positivity
  have hp := ENNReal.mul_pos (bridge_small_ball hε).ne' hP.ne'
  rw [← indep_bridge_endpoint.measure_inter_preimage_eq_mul _ _
    Metric.isOpen_ball.measurableSet hU.measurableSet] at hp
  refine hp.trans_le (measure_mono ?_)
  rintro w ⟨hw, hw'⟩ s hs
  have hs1 : s ≤ 1 := by simpa using hs.2
  let t : unitInterval := ⟨s, s.val_nonneg, NNReal.coe_le_one.mpr hs1⟩
  have hZ : ‖standardBrownianBridgePath w‖ < ε := by
    simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hw
  have hB := ((standardBrownianBridgePath w).norm_coe_le_norm t).trans_lt hZ
  rw [standardBrownianBridgePath_apply, brownianBridge_apply] at hB
  change ‖w s - (s : ℝ) / ((1 : ℝ≥0) : ℝ) * w 1‖ < ε at hB
  rw [NNReal.coe_one, div_one, Real.norm_eq_abs] at hB
  have h₁ : |β * (w s - s * w 1)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hβ]
    exact (mul_le_mul_of_nonneg_left hB.le hβ.le).trans_eq (mul_div_cancel₀ _ hβ.ne')
  have h₂ : |(s : ℝ) * (β * w 1 - K)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (s : ℝ) from s.val_nonneg)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (NNReal.coe_le_one.mpr hs1)).trans
      (le_of_lt (show |β * w 1 - K| < 1 / 2 from hw'))
  rw [NNReal.coe_one, div_one, show β * w s - K * (s : ℝ) =
    β * (w s - s * w 1) + s * (β * w 1 - K) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves _))

private def rescalePath (r : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => (Real.sqrt ((r ^ 2 : ℝ≥0) : ℝ))⁻¹ * w (r ^ 2 * t), by fun_prop⟩

private lemma rescale_bound_iff (β K : ℝ) {r : ℝ≥0} (hr : 0 < r)
    (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    |β * rescalePath r w t - K * (t : ℝ) / ((1 : ℝ≥0) : ℝ)| ≤ ((1 : ℝ≥0) : ℝ) ↔
      |β * w (r ^ 2 * t) - K * ((r ^ 2 * t : ℝ≥0) : ℝ) / (r : ℝ)| ≤ (r : ℝ) := by
  have hr' := NNReal.coe_pos.mpr hr
  have heq : β * rescalePath r w t - K * (t : ℝ) =
      (β * w (r ^ 2 * t) - K * ((r ^ 2 * t : ℝ≥0) : ℝ) / (r : ℝ)) / (r : ℝ) := by
    simp only [rescalePath, ContinuousMap.coe_mk, NNReal.coe_mul, NNReal.coe_pow,
      Real.sqrt_sq hr'.le]
    field_simp
  rw [NNReal.coe_one, div_one, heq, abs_div, abs_of_pos hr', div_le_one hr']

private lemma scale_linearTube (β K : ℝ) {r : ℝ≥0} (hr : 0 < r) :
    wienerMeasure (linearTube β K r) = wienerMeasure (linearTube β K 1) := by
  have hpre : rescalePath r ⁻¹' linearTube β K 1 = linearTube β K r := by
    ext w
    constructor
    · intro hw s hs
      have ht : s / r ^ 2 ∈ Icc 0 (1 ^ 2 : ℝ≥0) := by
        rw [one_pow]
        exact ⟨bot_le, (div_le_one (pow_pos hr 2)).mpr hs.2⟩
      have h := (rescale_bound_iff β K hr w _).mp (hw _ ht)
      rwa [mul_div_cancel₀ _ (pow_pos hr 2).ne'] at h
    · intro hw t ht
      have ht' : t ≤ 1 := by simpa using ht.2
      exact (rescale_bound_iff β K hr w t).mpr
        (hw _ ⟨bot_le, mul_le_of_le_one_right bot_le ht'⟩)
  have hm : Measurable (rescalePath r) :=
    ContinuousMap.measurable_iff_eval.mpr fun t =>
      (ContinuousMap.measurable_eval (r ^ 2 * t)).const_mul _
  have hscale : wienerMeasure.map (rescalePath r) = wienerMeasure :=
    map_scale_wienerMeasure (pow_pos hr 2).ne'
  rw [← hpre, ← Measure.map_apply hm (measurableSet_linearTube _ _ _), hscale]

private lemma neg_linearTube (β K : ℝ) (r : ℝ≥0) :
    wienerMeasure (linearTube β (-K) r) = wienerMeasure (linearTube β K r) := by
  have hpre : (fun w : C(ℝ≥0, ℝ) => -w) ⁻¹' linearTube β K r = linearTube β (-K) r := by
    ext w
    change (∀ s ∈ Set.Icc 0 (r ^ 2), |β * -w s - K * (s : ℝ) / (r : ℝ)| ≤ (r : ℝ)) ↔ _
    have h (s : ℝ≥0) : β * -w s - K * (s : ℝ) / (r : ℝ) =
        -(β * w s - -K * (s : ℝ) / (r : ℝ)) := by ring
    simp only [linearTube, Set.mem_ofPred_eq, h, abs_neg]
  rw [← hpre, ← Measure.map_apply measurable_neg (measurableSet_linearTube _ _ _),
    map_neg_wienerMeasure]

theorem linearTubeProbability {β K : ℝ} (hβ : 0 < β) :
    ∃ p : ℝ≥0∞, 0 < p ∧ ∀ r : ℝ≥0, 0 < r →
      TauCeti.wienerMeasure (linearTube β K r) = p ∧
      TauCeti.wienerMeasure (linearTube β (-K) r) = p := by
  refine ⟨wienerMeasure (linearTube β K 1), unit_linearTube_pos hβ K, fun r hr => ?_⟩
  exact ⟨scale_linearTube β K hr, (neg_linearTube β K r).trans (scale_linearTube β K hr)⟩

end BCF
end
end

/- BrownianCrystallineFlow.Probability.Future -/
section
open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal

noncomputable section
namespace BCF

def futurePath (τ : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun u => w (τ + u) - w τ, by fun_prop⟩

def pastPath (τ : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun u => w (min τ u), by fun_prop⟩

theorem measurable_futurePath (τ : ℝ≥0) : Measurable (futurePath τ) := by
  exact ContinuousMap.measurable_iff_eval.mpr fun u =>
    (ContinuousMap.measurable_eval (τ + u)).sub (ContinuousMap.measurable_eval τ)

theorem measurable_pastPath (τ : ℝ≥0) : Measurable (pastPath τ) := by
  exact ContinuousMap.measurable_iff_eval.mpr fun u =>
    ContinuousMap.measurable_eval (min τ u)

theorem map_futurePath (τ : ℝ≥0) :
    wienerMeasure.map (futurePath τ) = wienerMeasure := by
  exact map_shift_wienerMeasure τ

private lemma comap_path_le_of_eval {Ω T : Type*} (F : Ω → T → ℝ)
    (X : Ω → C(ℝ≥0, ℝ)) (u : ℝ≥0 → T) (h : ∀ w t, X w t = F w (u t)) :
    MeasurableSpace.comap X inferInstance ≤ MeasurableSpace.comap F inferInstance := by
  let : MeasurableSpace Ω := MeasurableSpace.comap F inferInstance
  have hF : Measurable F := Measurable.of_comap_le le_rfl
  apply Measurable.comap_le
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  simp only [h]
  exact (measurable_pi_apply (u t)).comp hF

theorem indepFun_pastPath_futurePath (τ : ℝ≥0) :
    IndepFun (pastPath τ) (futurePath τ) wienerMeasure := by
  have hi := (isPreBrownianReal_eval_wienerMeasure.indepFun_shift τ).symm
  exact indep_of_indep_of_le hi
    (comap_path_le_of_eval _ (pastPath τ)
      (fun u => (⟨min τ u, min_le_left τ u⟩ : Iic τ)) (fun _ _ => rfl))
    (comap_path_le_of_eval _ (futurePath τ) id (fun _ _ => rfl))

theorem preimage_pastPath_linearTube (β K : ℝ) (r : ℝ≥0) :
    pastPath (r ^ 2) ⁻¹' linearTube β K r = linearTube β K r := by
  ext w
  have heq (s : ℝ≥0) (hs : s ∈ Icc 0 (r ^ 2)) : pastPath (r ^ 2) w s = w s :=
    congrArg w (min_eq_right hs.2)
  constructor
  · intro hw s hs
    simpa only [heq s hs] using hw s hs
  · intro hw s hs
    rw [heq s hs]
    exact hw s hs

theorem measure_linearTube_inter_preimage_futurePath (β K : ℝ) (r : ℝ≥0)
    {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet A) :
    wienerMeasure (linearTube β K r ∩ futurePath (r ^ 2) ⁻¹' A) =
      wienerMeasure (linearTube β K r) * wienerMeasure A := by
  have h := (indepFun_pastPath_futurePath (r ^ 2)).measure_inter_preimage_eq_mul
    _ _ (measurableSet_linearTube β K r) hA
  rwa [preimage_pastPath_linearTube, ← Measure.map_apply (measurable_futurePath _) hA,
    map_futurePath] at h

end BCF
end
end

/- BrownianCrystallineFlow.Probability.FutureFiltration -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

noncomputable section
namespace BCF

abbrev futureSigma (τ : ℝ≥0) : MeasurableSpace C(ℝ≥0, ℝ) :=
  MeasurableSpace.comap (futurePath τ) inferInstance

theorem antitone_futureSigma : Antitone futureSigma := by
  intro s t hst
  refine MeasurableSpace.comap_le_comap_of_eq_comp (futurePath (t - s))
    (measurable_futurePath _) ?_
  funext w
  ext u
  change w (t + u) - w t =
    (w (s + (t - s + u)) - w s) - (w (s + (t - s)) - w s)
  rw [sub_sub_sub_cancel_right, ← add_assoc, add_tsub_cancel_of_le hst]

def futureFiltration {τ : ℕ → ℝ≥0} (hm : Antitone τ) :
    Filtration ℕ (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) where
  seq n := futureSigma (τ n)
  mono' := fun _ _ h => antitone_futureSigma (hm h)
  le' n := (measurable_futurePath (τ n)).comap_le

private lemma measurable_path_of_pointwise {Ω : Type*} {m : MeasurableSpace Ω}
    (X : ℕ → Ω → C(ℝ≥0, ℝ)) (Y : Ω → C(ℝ≥0, ℝ))
    (hX : ∀ n, Measurable[m] (X n))
    (h : ∀ w t, Tendsto (fun n => X n w t) atTop (𝓝 (Y w t))) : Measurable[m] Y := by
  let : MeasurableSpace Ω := m
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  exact measurable_of_tendsto_metrizable
    (f := fun n w => X n w t) (fun n => (ContinuousMap.measurable_eval t).comp (hX n))
    (tendsto_pi_nhds.mpr fun w => h w t)

theorem iSup_futureSigma_eq {τ : ℕ → ℝ≥0} (hτ : Tendsto τ atTop (𝓝 0)) :
    (⨆ n, futureSigma (τ n)) = futureSigma 0 := by
  refine le_antisymm (iSup_le fun n => antitone_futureSigma (show 0 ≤ τ n from bot_le)) ?_
  have hX (n : ℕ) : Measurable[⨆ i, futureSigma (τ i)] (futurePath (τ n)) :=
    Measurable.of_comap_le (le_iSup (fun i => futureSigma (τ i)) n)
  refine (measurable_path_of_pointwise (fun n => futurePath (τ n)) (futurePath 0)
    hX ?_).comap_le
  intro w t
  have hc : Continuous (fun s : ℝ≥0 => w (s + t) - w s) := by fun_prop
  exact (hc.tendsto 0).comp hτ

theorem measurable_futurePath_zero_iSup {τ : ℕ → ℝ≥0} (hm : Antitone τ)
    (hτ : Tendsto τ atTop (𝓝 0)) :
    Measurable[⨆ n, futureFiltration hm n] (futurePath 0) := by
  exact Measurable.of_comap_le (iSup_futureSigma_eq hτ).ge

theorem futurePath_zero_ae_eq_id : futurePath 0 =ᵐ[wienerMeasure] id := by
  filter_upwards [ae_eval_zero_wienerMeasure] with w hw
  ext t
  change w (0 + t) - w 0 = w t
  rw [zero_add, hw, sub_zero]

theorem exists_measurableSet_iSup_ae_eq {τ : ℕ → ℝ≥0} (hm : Antitone τ)
    (hτ : Tendsto τ atTop (𝓝 0)) {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet A) :
    ∃ B : Set C(ℝ≥0, ℝ), MeasurableSet[⨆ n, futureFiltration hm n] B ∧
      B =ᵐ[wienerMeasure] A := by
  exact ⟨futurePath 0 ⁻¹' A, hA.preimage (measurable_futurePath_zero_iSup hm hτ),
    futurePath_zero_ae_eq_id.preimage A⟩

end BCF
end
end

/- BrownianCrystallineFlow.Probability.Deficit -/
section
open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology ProbabilityTheory

noncomputable section
namespace BCF

def centeredJoin (τ : ℝ≥0) (z : PathSpace × PathSpace) : PathSpace :=
  ⟨fun t => z.2 (min τ t) - z.2 0 + (z.1 (t - τ) - z.1 0), by fun_prop⟩

theorem measurable_centeredJoin (τ : ℝ≥0) : Measurable (centeredJoin τ) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (((ContinuousMap.measurable_eval (min τ t)).comp measurable_snd).sub
    ((ContinuousMap.measurable_eval 0).comp measurable_snd)).add
    (((ContinuousMap.measurable_eval (t - τ)).comp measurable_fst).sub
    ((ContinuousMap.measurable_eval 0).comp measurable_fst))

private lemma centeredJoin_before {τ t : ℝ≥0} (ht : t ≤ τ) (y x : PathSpace) :
    centeredJoin τ (y, x) t = futurePath 0 x t := by
  change x (min τ t) - x 0 + (y (t - τ) - y 0) = x (0 + t) - x 0
  rw [min_eq_right ht, tsub_eq_zero_of_le ht, sub_self, add_zero, zero_add]

private lemma goodPath_centeredJoin (τ : ℝ≥0) (y x : PathSpace) :
    GoodPath (centeredJoin τ (y, x)) := by
  refine ⟨(centeredJoin τ (y, x)).continuous, ?_⟩
  rw [centeredJoin_before (show 0 ≤ τ from bot_le)]
  change x (0 + 0) - x 0 = 0
  rw [zero_add, sub_self]

theorem centeredJoin_future_past (τ : ℝ≥0) (w : PathSpace) :
    centeredJoin τ (futurePath τ w, pastPath τ w) = futurePath 0 w := by
  ext t
  rcases le_total t τ with h | h
  · rw [centeredJoin_before h]
    change w (min τ (0 + t)) - w (min τ 0) = w (0 + t) - w 0
    rw [zero_add, min_eq_right h, min_eq_right (show 0 ≤ τ from bot_le)]
  · change w (min τ (min τ t)) - w (min τ 0) +
      (w (τ + (t - τ)) - w τ - (w (τ + 0) - w τ)) = w (0 + t) - w 0
    rw [min_eq_left h, min_eq_left (le_refl τ), min_eq_right (show 0 ≤ τ from bot_le),
      add_tsub_cancel_of_le h, add_zero, zero_add]
    ring

theorem futurePath_centeredJoin (τ : ℝ≥0) (y x : PathSpace) :
    futurePath τ (centeredJoin τ (y, x)) = futurePath 0 y := by
  ext t
  change x (min τ (τ + t)) - x 0 + (y (τ + t - τ) - y 0) -
    (x (min τ τ) - x 0 + (y (τ - τ) - y 0)) = y (0 + t) - y 0
  rw [min_eq_left (le_add_right le_rfl), add_tsub_cancel_left, min_eq_left (le_refl τ), tsub_self, zero_add]
  ring

theorem condExp_centered_eq_section {A : Set PathSpace} (hA : MeasurableSet A) (τ : ℝ≥0) :
    wienerMeasure[(futurePath 0 ⁻¹' A).indicator (fun _ => (1 : ℝ)) | futureSigma τ]
      =ᵐ[wienerMeasure] fun w =>
        (wienerMeasure.map (pastPath τ)).real {x | centeredJoin τ (futurePath τ w, x) ∈ A} := by
  let D := centeredJoin τ ⁻¹' A
  let f := D.indicator (fun _ => (1 : ℝ))
  have hD : MeasurableSet D := hA.preimage (measurable_centeredJoin τ)
  have hf : StronglyMeasurable f := stronglyMeasurable_const.indicator hD
  have heq : (fun w => f (futurePath τ w, pastPath τ w)) =
      (futurePath 0 ⁻¹' A).indicator (fun _ => (1 : ℝ)) := by
    funext w
    have h (z : PathSpace × PathSpace) :
        f z = A.indicator (fun _ => (1 : ℝ)) (centeredJoin τ z) :=
      Set.indicator_comp_right (centeredJoin τ) (s := A) (g := fun _ => (1 : ℝ))
    rw [h, centeredJoin_future_past]
    exact (Set.indicator_comp_right (futurePath 0) (s := A) (g := fun _ => (1 : ℝ))).symm
  have hint : Integrable (fun w => f (futurePath τ w, pastPath τ w)) wienerMeasure := by
    rw [heq]
    exact (integrable_const _).indicator (hA.preimage (measurable_futurePath 0))
  have hc := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (μ := wienerMeasure) (m := futureSigma τ) (X := futurePath τ) (Y := pastPath τ)
    (measurable_futurePath τ).comap_le (comap_measurable _) (measurable_pastPath τ)
    (indepFun_pastPath_futurePath τ) hf hint
  rw [heq] at hc
  filter_upwards [hc] with w hw
  rw [hw]
  let g := fun x : PathSpace => (futurePath τ w, x)
  have hg : Measurable g := measurable_const.prodMk measurable_id
  have hsec : (fun x => f (futurePath τ w, x)) =
      (g ⁻¹' D).indicator (1 : PathSpace → ℝ) := by
    funext x
    exact (Set.indicator_comp_right g (s := D) (g := fun _ => (1 : ℝ))).symm
  rw [hsec]
  exact integral_indicator_one (hD.preimage hg)

private lemma centeredPastTube_mass (β K : ℝ) (r : ℝ≥0) :
    (wienerMeasure.map (pastPath (r ^ 2))) (futurePath 0 ⁻¹' linearTube β K r) =
      wienerMeasure (linearTube β K r) := by
  have heq : futurePath 0 ∘ pastPath (r ^ 2) = pastPath (r ^ 2) ∘ futurePath 0 := by
    funext w
    ext t
    change w (min (r ^ 2) (0 + t)) - w (min (r ^ 2) 0) = w (0 + min (r ^ 2) t) - w 0
    rw [zero_add, zero_add, min_eq_right (show 0 ≤ r ^ 2 from bot_le)]
  have hm := measurableSet_linearTube β K r
  rw [Measure.map_apply (measurable_pastPath _) (hm.preimage (measurable_futurePath 0)),
    ← Set.preimage_comp, heq, Set.preimage_comp, preimage_pastPath_linearTube,
    ← Measure.map_apply (measurable_futurePath 0) hm, map_futurePath]

private lemma centeredJoin_mem_tube {β K : ℝ} {r : ℝ≥0} {x : PathSpace} (y : PathSpace)
    (hx : x ∈ futurePath 0 ⁻¹' linearTube β K r) :
    centeredJoin (r ^ 2) (y, x) ∈ linearTube β K r := by
  intro t ht
  rw [centeredJoin_before ht.2]
  exact hx t ht

theorem measure_section_le {A : Set PathSpace} {β K : ℝ} {r : ℝ≥0} {p : ℝ≥0∞}
    (hplus : wienerMeasure (linearTube β K r) = p)
    (hminus : wienerMeasure (linearTube β (-K) r) = p)
    (hex : ∀ u v : PathSpace, GoodPath u → GoodPath v →
      u ∈ linearTube β K r → v ∈ linearTube β (-K) r →
      futurePath (r ^ 2) u = futurePath (r ^ 2) v → u ∈ A → v ∈ A → False)
    (y : PathSpace) :
    (wienerMeasure.map (pastPath (r ^ 2))).real {x | centeredJoin (r ^ 2) (y, x) ∈ A}
      ≤ 1 - p.toReal := by
  let D := {x | centeredJoin (r ^ 2) (y, x) ∈ A}
  have bound (d : ℝ) (hd : wienerMeasure (linearTube β d r) = p)
      (hs : D ⊆ (futurePath 0 ⁻¹' linearTube β d r)ᶜ) :
      (wienerMeasure.map (pastPath (r ^ 2))).real D ≤ 1 - p.toReal := by
    refine (measureReal_mono hs).trans_eq ?_
    have hm := (measurableSet_linearTube β d r).preimage (measurable_futurePath 0)
    rw [probReal_compl_eq_one_sub hm, measureReal_def, centeredPastTube_mass, hd]
  by_cases h : ∃ x ∈ D, x ∈ futurePath 0 ⁻¹' linearTube β K r
  · obtain ⟨x, hx, ht⟩ := h
    apply bound (-K) hminus
    intro z hz htz
    exact hex _ _ (goodPath_centeredJoin _ y x) (goodPath_centeredJoin _ y z)
      (centeredJoin_mem_tube y ht) (centeredJoin_mem_tube y htz)
      ((futurePath_centeredJoin _ y x).trans (futurePath_centeredJoin _ y z).symm) hx hz
  · exact bound K hplus fun x hx ht => h ⟨x, hx, ht⟩

theorem conditionalGap {A : Set PathSpace} (hA : MeasurableSet A)
    {β K : ℝ} {r : ℝ≥0} {p : ℝ≥0∞}
    (hplus : wienerMeasure (linearTube β K r) = p)
    (hminus : wienerMeasure (linearTube β (-K) r) = p)
    (hex : ∀ u v : PathSpace, GoodPath u → GoodPath v →
      u ∈ linearTube β K r → v ∈ linearTube β (-K) r →
      futurePath (r ^ 2) u = futurePath (r ^ 2) v → u ∈ A → v ∈ A → False) :
    ∀ᵐ w ∂wienerMeasure,
      (wienerMeasure[(futurePath 0 ⁻¹' A).indicator (fun _ => (1 : ℝ)) | futureSigma (r ^ 2)]) w
        ≤ 1 - p.toReal := by
  filter_upwards [condExp_centered_eq_section hA (r ^ 2)] with w hw
  rw [hw]
  exact measure_section_le hplus hminus hex (futurePath (r ^ 2) w)

theorem null_of_tube_exclusion {A : Set PathSpace} (hA : MeasurableSet A)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) {δ : ℝ≥0} (hδ : 0 < δ)
    (hex : ∀ r : ℝ≥0, 0 < r → r < δ → ∀ u v : PathSpace, GoodPath u → GoodPath v →
      u ∈ linearTube β K r → v ∈ linearTube β (-K) r →
      futurePath (r ^ 2) u = futurePath (r ^ 2) v → u ∈ A → v ∈ A → False) :
    TauCeti.wienerMeasure A = 0 := by
  obtain ⟨p, hp, hmass⟩ := linearTubeProbability (K := K) hβ
  have hpfin : p ≠ ∞ := by
    rw [← (hmass 1 one_pos).1]
    exact measure_ne_top _ _
  obtain ⟨r, hr, hbounds, hlim⟩ := exists_seq_strictAnti_tendsto' hδ
  let τ := fun n => r n ^ 2
  have hm : Antitone τ := fun i j hij =>
    pow_le_pow_left₀ (show 0 ≤ r j from bot_le) (hr.antitone hij) 2
  have hτ : Tendsto τ atTop (𝓝 0) := by
    simpa only [zero_pow (show (2 : ℕ) ≠ 0 by decide)] using hlim.pow 2
  have hB := hA.preimage (measurable_futurePath_zero_iSup hm hτ)
  have heq : wienerMeasure (futurePath 0 ⁻¹' A) = wienerMeasure A := by
    rw [← Measure.map_apply (measurable_futurePath 0) hA, map_futurePath]
  rw [← heq]
  apply CrystallinePilot.null_of_condExp_indicator_gap (futureFiltration hm) hB
    (ENNReal.toReal_pos hp.ne' hpfin)
  intro n
  obtain ⟨hpos, hsmall⟩ := hbounds n
  obtain ⟨hplus, hminus⟩ := hmass (r n) hpos
  exact conditionalGap hA hplus hminus (hex (r n) hpos hsmall)

end BCF
end
end

/- BrownianCrystallineFlow.Probability.Extrema -/
section
open MeasureTheory Set

namespace BCF

variable {N : ℕ}

theorem extremaValuesContinuous {K : Set (Y N)} (hk : IsCompact K) :
    Continuous (fun u : C(Y N, ℝ) => sInf (u '' K)) ∧
    Continuous (fun u : C(Y N, ℝ) => sSup (u '' K)) := by
  have he : Continuous (fun p : C(Y N, ℝ) × Y N => p.1 p.2) := continuous_eval
  exact ⟨hk.continuous_sInf (f := fun u : C(Y N, ℝ) => ⇑u) he,
    hk.continuous_sSup (f := fun u : C(Y N, ℝ) => ⇑u) he⟩

theorem extremaValuesMeasurable {Ω : Type*} [MeasurableSpace Ω] {U : Ω → C(Y N, ℝ)}
    (hu : StronglyMeasurable U) {K : Set (Y N)} (hk : IsCompact K) :
    Measurable (fun ξ => sInf (U ξ '' K)) ∧ Measurable (fun ξ => sSup (U ξ '' K)) := by
  obtain ⟨hmin, hmax⟩ := extremaValuesContinuous hk
  exact ⟨(hmin.comp_stronglyMeasurable hu).measurable,
    (hmax.comp_stronglyMeasurable hu).measurable⟩

theorem extremaMeasurable {Ω : Type*} [MeasurableSpace Ω] {U : Ω → C(Y N, ℝ)}
    (hu : StronglyMeasurable U) {K : Set (Y N)} (hk : IsCompact K) :
    MeasurableSet {ξ | IsLeast (U ξ '' K) 0} ∧ MeasurableSet {ξ | IsGreatest (U ξ '' K) 0} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [IsLeast, IsGreatest]
  have hmin (ξ : Ω) : IsLeast (U ξ '' K) 0 ↔ sInf (U ξ '' K) = 0 := by
    refine ⟨IsLeast.csInf_eq, fun h => ?_⟩
    exact h ▸ (hk.image (U ξ).continuous).isLeast_sInf (hne.image (U ξ))
  have hmax (ξ : Ω) : IsGreatest (U ξ '' K) 0 ↔ sSup (U ξ '' K) = 0 := by
    refine ⟨IsGreatest.csSup_eq, fun h => ?_⟩
    exact h ▸ (hk.image (U ξ).continuous).isGreatest_sSup (hne.image (U ξ))
  obtain ⟨hi, hs⟩ := extremaValuesMeasurable hu hk
  simp_rw [hmin, hmax]
  exact ⟨(measurableSet_singleton 0).preimage hi, (measurableSet_singleton 0).preimage hs⟩

end BCF
end

/- BrownianCrystallineFlow.Probability.Atom -/
section
open Filter MeasureTheory Set
open scoped NNReal

namespace BCF

theorem noZeroExtrema {N : ℕ} {S : FlowMap N} (hS : StronglyMeasurable S)
    {β : ℝ} (hβ : 0 < β)
    (hsep : ∀ D : Set (Y N), IsCompact D → D.Nonempty → (∀ p ∈ D, 0 < p.2) →
      ∃ K : ℝ, 0 < K ∧ ∃ δ : ℝ≥0, 0 < δ ∧
        ∀ r : ℝ≥0, 0 < r → r < δ → ∀ u v : PathSpace, GoodPath u → GoodPath v →
          u ∈ linearTube β K r → v ∈ linearTube β (-K) r →
          futurePath (r ^ 2) u = futurePath (r ^ 2) v →
            ∀ p ∈ D, S (β • u) p ≤ 0 → 0 ≤ S (β • v) p → False) :
    NoZeroExtrema (fun w : PathSpace => S (β • w)) TauCeti.wienerMeasure := by
  intro D hD hne hpos
  obtain ⟨K, _, δ, hδ, hsplit⟩ := hsep D hD hne hpos
  let U : PathSpace → C(Y N, ℝ) := fun w => S (β • w)
  have hscale : Measurable (fun w : PathSpace => β • w) := measurable_id.const_smul β
  have hU : StronglyMeasurable U := hS.comp_measurable hscale
  obtain ⟨hmin, hmax⟩ := extremaMeasurable hU hD
  refine Filter.Eventually.and ?_ ?_
  · have hnull : TauCeti.wienerMeasure {w | IsLeast (U w '' D) 0} = 0 := by
      apply null_of_tube_exclusion hmin hβ K hδ
      intro r hr hrδ u v hu hv htu htv hf h₁ h₂
      obtain ⟨p, hp, he⟩ := h₁.1
      exact hsplit r hr hrδ u v hu hv htu htv hf p hp he.le
        (h₂.2 (Set.mem_image_of_mem (U v) hp))
    simpa only [ae_iff, not_not] using hnull
  · have hnull : TauCeti.wienerMeasure {w | IsGreatest (U w '' D) 0} = 0 := by
      apply null_of_tube_exclusion hmax hβ K hδ
      intro r hr hrδ u v hu hv htu htv hf h₁ h₂
      obtain ⟨p, hp, he⟩ := h₂.1
      exact hsplit r hr hrδ u v hu hv htu htv hf p hp
        (h₁.2 (Set.mem_image_of_mem (U u) hp)) he.ge
    simpa only [ae_iff, not_not] using hnull

end BCF
end

/- BrownianCrystallineFlow.Canonical -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

theorem compactTubeSeparation {φ ψ : Field N} {g : Force N} {E : Set (X N)}
    {J : Solver N} {S : FlowMap N} (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ)
    (hg : LocalForce (polar ψ) g) (he : Initial (polar ψ) E) (h₂ : CMNP.compare φ)
    (hj : IsSolver φ J) (hS : FlowProperties φ ψ g E J S) :
    ∃ K : ℝ, 0 < K ∧ ∀ D : Set (Y N), IsCompact D → D.Nonempty → (∀ p ∈ D, 0 < p.2) →
      ∃ δ : ℝ≥0, 0 < δ ∧
        ∀ r : ℝ≥0, 0 < r → r < δ → ∀ β : ℝ, ∀ u v : PathSpace, GoodPath u → GoodPath v →
          u ∈ linearTube β K r → v ∈ linearTube β (-K) r →
          futurePath (r ^ 2) u = futurePath (r ^ 2) v →
            ∀ p ∈ D, S (β • u) p ≤ 0 → 0 ≤ S (β • v) p → False := by
  have hσ := hψ.polar_norm
  have hf := (sd_lip hσ he.1).continuous
  have hlip := sd_lipschitz hσ hσ.continuous he.1
  obtain ⟨c,C,hc,hC,hcomp⟩ := polarComparison hφ hψ
  obtain ⟨a,d,ha,hd,hpor⟩ := he.2.2
  obtain ⟨b,L,K,hb₀,hscale,hL,hlarge,hK⟩ := excursionParameters hN hc hC ha
  have hLp : 0 < L := zero_lt_one.trans_le hL
  refine ⟨K, by linarith only [hL,hK], ?_⟩
  intro D hD hne hpos
  have htime : Continuous (fun p : Y N => (p.2:ℝ)) := NNReal.continuous_coe.comp continuous_snd
  obtain ⟨p₀,hp₀,hmin⟩ := hD.exists_isMinOn hne htime.continuousOn
  obtain ⟨p₁,hp₁,hmax⟩ := hD.exists_isMaxOn hne htime.continuousOn
  have ht₀ := NNReal.coe_pos.mpr (hpos _ hp₀)
  let T := (p₁.2:ℝ)
  obtain ⟨G,M,hG,hM,hb⟩ := hg.2 T (NNReal.coe_pos.mpr (hpos _ hp₁))
  have small : ∀ᶠ r : ℝ in 𝓝 0, L*r < d ∧ G*r < 1 ∧ r^2 < (p₀.2:ℝ) := by
    have hc₁ : Continuous (fun r : ℝ => L*r) := by fun_prop
    have hc₂ : Continuous (fun r : ℝ => G*r) := by fun_prop
    have hc₃ : Continuous (fun r : ℝ => r^2) := by fun_prop
    exact ((hc₁.tendsto 0).eventually (gt_mem_nhds (by simpa using hd : L*0 < d))).and
      (((hc₂.tendsto 0).eventually (gt_mem_nhds (by simp : G*0 < 1))).and
        ((hc₃.tendsto 0).eventually (gt_mem_nhds (by simpa using ht₀ : (0:ℝ)^2 < (p₀.2:ℝ)))))
  obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (small.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  change 0 < δ at hδ
  refine ⟨δ.toNNReal, by rw [← NNReal.coe_pos,Real.coe_toNNReal _ hδ.le]; exact hδ, ?_⟩
  intro r hr hrδ β u v hu hv htu htv hfuture p hp hx hy
  have hr' := NNReal.coe_pos.mpr hr
  have hrδ' : (r:ℝ) < δ := (NNReal.coe_lt_coe.mpr hrδ).trans_eq (Real.coe_toNNReal _ hδ.le)
  obtain ⟨hrd,hrg,hrt⟩ := hs (show (r:ℝ) ∈ Ioo (0:ℝ) δ from ⟨hr',hrδ'⟩)
  have ht : (r:ℝ)^2 ≤ (p.2:ℝ) := hrt.le.trans (hmin hp)
  have htT : (p.2:ℝ) ≤ T := hmax hp
  have good (z : PathSpace) (hz : GoodPath z) : GoodPath (β • z : PathSpace) := by
    refine ⟨(β • z : PathSpace).continuous, ?_⟩
    change β * z 0 = 0
    rw [hz.2,mul_zero]
  obtain ⟨_,_,_,hpaths⟩ := hS.2.2
  have hplus := (hpaths _ (good u hu)).1
  have hminus := (hpaths _ (good v hv)).1
  have hm (s : ℝ≥0) (hle : (s:ℝ) ≤ (r:ℝ)^2) : s ∈ Icc 0 (r^2) :=
    ⟨bot_le, NNReal.coe_le_coe.mp (by rwa [NNReal.coe_pow])⟩
  have hneg (s : ℝ≥0) (hle : (s:ℝ) ≤ (r:ℝ)^2) :
      |(β • v : PathSpace) s + K*(s:ℝ)/(r:ℝ)| ≤ (r:ℝ) := by
    change |β * v s + K*(s:ℝ)/(r:ℝ)| ≤ (r:ℝ)
    simpa only [neg_mul, neg_div, sub_neg_eq_add] using htv s (hm s hle)
  have heq (s : ℝ≥0) (hlo : (r:ℝ)^2 ≤ (s:ℝ)) (_hi : (s:ℝ) ≤ T) :
      (β • u : PathSpace) s - (β • u : PathSpace) ((r:ℝ)^2).toNNReal =
      (β • v : PathSpace) s - (β • v : PathSpace) ((r:ℝ)^2).toNNReal := by
    have hs' : r^2 ≤ s := NNReal.coe_le_coe.mp (by rwa [NNReal.coe_pow])
    have he' := congrArg (fun z : PathSpace => z (s-r^2)) hfuture
    change u (r^2 + (s-r^2)) - u (r^2) = v (r^2 + (s-r^2)) - v (r^2) at he'
    rw [add_tsub_cancel_of_le hs'] at he'
    rw [show ((r:ℝ)^2).toNNReal = r^2 by rw [← NNReal.coe_pow,Real.toNNReal_coe]]
    change β*u s - β*u (r^2) = β*v s - β*v (r^2)
    rw [← mul_sub, ← mul_sub,he']
  have hg' := twoExcursions (w := (β • u : PathSpace)) (v := (β • v : PathSpace))
    hN hφ hσ hj h₂ hg hG hM hb hc hC hcomp hb₀ hscale hL hlarge hK hf hlip hr'
    (ht.trans htT) hrg.le (fun x => hpor x _ (mul_pos hLp hr') hrd) (good u hu) (good v hv)
    (fun s hle => htu s (hm s hle)) hneg heq hplus hminus p.2 ht htT p.1 p.1 hx hy
  rw [sub_self, (hσ.2.1 0).mpr rfl] at hg'
  exact (mul_pos hr' (Real.exp_pos _)).not_ge hg'

theorem canonical11 (φ ψ : Field N) (g : Force N) (E : Set (X N)) (β : ℝ) :
    Canonical11 φ ψ g E β := by
  intro hN hφ hψ hg he hβ h₂ J hj S hS ν hν
  rw [TauCeti.eq_wienerMeasure_iff_isBrownianReal.mpr hν]
  obtain ⟨K,hK,hs⟩ := compactTubeSeparation hN hφ hψ hg he h₂ hj hS
  refine noZeroExtrema hS.1 hβ ?_
  intro D hD hne hpos
  obtain ⟨δ,hδ,h⟩ := hs D hD hne hpos
  exact ⟨K,hK,δ,hδ,fun r hr hrδ => h r hr hrδ β⟩

end BCF
end
end

/- BrownianCrystallineFlow.Modulus -/
section
open Set

noncomputable section
namespace BCF

-- Split a segment according to σ, without changing the ambient metric.
private theorem splitForModulus {N : ℕ} {σ : Field N} (hσ : NormData σ)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) {x y : X N} (hxy : σ (x - y) ≤ r + δ) :
    ∃ z, σ (x - z) ≤ r ∧ σ (z - y) ≤ δ := by
  have hp : 0 < r + δ := add_pos_of_nonneg_of_pos hr hδ
  have bound (u : ℝ) (hu : 0 ≤ u) : σ ((u / (r + δ)) • (x - y)) ≤ u := by
    have hu' := div_nonneg hu hp.le
    rw [hσ.2.2.1, abs_of_nonneg hu']
    exact (mul_le_mul_of_nonneg_left hxy hu').trans_eq (div_mul_cancel₀ _ hp.ne')
  refine ⟨x - (r / (r + δ)) • (x - y), ?_, ?_⟩
  · rw [sub_sub_cancel]
    exact bound r hr
  · have he : x - (r / (r + δ)) • (x - y) - y = (δ / (r + δ)) • (x - y) := by
      rw [sub_right_comm, sub_eq_iff_eq_add, add_comm, ← add_smul, ← add_div,
        div_self hp.ne', one_smul]
    rw [he]
    exact bound δ hδ.le

theorem hasModulus {N : ℕ} {σ f : Field N} (hσ : NormData σ) (hf : UniformContinuous f) :
    ∃ ω : ℝ → ℝ, Continuous ω ∧ Monotone ω ∧ ω 0 = 0 ∧
      ∀ x y, |f x - f y| ≤ ω (σ (x - y)) := by
  have small (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ x y, σ (x - y) ≤ δ → dist (f x) (f y) ≤ ε := by
    obtain ⟨c, _, hc, _, he⟩ := hσ.equiv
    obtain ⟨d, hd, hu⟩ := Metric.uniformContinuous_iff_le.mp hf ε hε
    refine ⟨c * d, mul_pos hc hd, fun x y hxy => hu ?_⟩
    rw [dist_eq_norm]
    exact (mul_le_mul_iff_right₀ hc).mp ((he (x - y)).1.trans hxy)
  let D (r : ℝ) : Set ℝ :=
    {u | ∃ x y, σ (x - y) ≤ max r 0 ∧ u = dist (f x) (f y)}
  have zero_mem (r : ℝ) : 0 ∈ D r := by
    refine ⟨0, 0, ?_, (dist_self _).symm⟩
    rw [sub_self, (hσ.2.1 0).mpr rfl]
    exact le_max_right _ _
  have eq_of_zero {x y : X N} (h : σ (x - y) ≤ 0) : x = y :=
    sub_eq_zero.mp ((hσ.2.1 _).mp (h.antisymm (hσ.1 _)))
  -- Any finite radius can be covered by finitely many short steps.
  have bounded (r : ℝ) : BddAbove (D r) := by
    obtain ⟨δ, hδ, hs⟩ := small 1 zero_lt_one
    have steps (n : ℕ) (x y : X N) (h : σ (x - y) ≤ (n : ℝ) * δ) :
        dist (f x) (f y) ≤ n := by
      induction n generalizing x y with
      | zero =>
        rw [Nat.cast_zero, zero_mul] at h
        rw [eq_of_zero h, dist_self, Nat.cast_zero]
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul] at h
        obtain ⟨z, hxz, hzy⟩ := splitForModulus hσ (mul_nonneg (Nat.cast_nonneg n) hδ.le) hδ h
        rw [Nat.cast_succ]
        exact (dist_triangle _ (f z) _).trans (add_le_add (ih x z hxz) (hs z y hzy))
    obtain ⟨n, hn⟩ := exists_nat_gt (max r 0 / δ)
    refine ⟨(n : ℝ), ?_⟩
    rintro _ ⟨x, y, h, rfl⟩
    exact steps n x y (h.trans ((div_lt_iff₀ hδ).mp hn).le)
  let ω (r : ℝ) := sSup (D r)
  have dominates {x y : X N} {r : ℝ} (h : σ (x - y) ≤ max r 0) :
      dist (f x) (f y) ≤ ω r := le_csSup (bounded r) ⟨x, y, h, rfl⟩
  refine ⟨ω, ?_, ?_, ?_, ?_⟩
  · -- The same radius δ controls increments of the supremum at every scale.
    apply UniformContinuous.continuous
    refine Metric.uniformContinuous_iff_le.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hs⟩ := small ε hε
    have change_bound (a b : ℝ) (hab : dist a b ≤ δ) : ω a - ω b ≤ ε := by
      rw [Real.dist_eq] at hab
      have hrad : max a 0 ≤ max b 0 + δ :=
        max_le ((sub_le_iff_le_add'.mp ((le_abs_self _).trans hab)).trans
          (add_le_add_left (le_max_left _ _) _)) (add_nonneg (le_max_right _ _) hδ.le)
      apply sub_le_iff_le_add'.mpr
      apply csSup_le ⟨0, zero_mem a⟩
      rintro _ ⟨x, y, hxy, rfl⟩
      obtain ⟨z, hxz, hzy⟩ := splitForModulus hσ (le_max_right b 0) hδ (hxy.trans hrad)
      exact (dist_triangle _ (f z) _).trans (add_le_add (dominates hxz) (hs z y hzy))
    refine ⟨δ, hδ, ?_⟩
    intro a b hab
    rw [Real.dist_eq, abs_le', neg_sub]
    exact ⟨change_bound a b hab, change_bound b a ((dist_comm _ _).trans_le hab)⟩
  · intro a b hab
    apply csSup_le_csSup (bounded b) ⟨0, zero_mem a⟩
    rintro _ ⟨x, y, h, rfl⟩
    exact ⟨x, y, h.trans (max_le_max_right _ hab), rfl⟩
  · refine le_antisymm (csSup_le ⟨0, zero_mem 0⟩ ?_) (le_csSup (bounded 0) (zero_mem 0))
    rintro _ ⟨x, y, h, rfl⟩
    rw [max_self] at h
    rw [eq_of_zero h, dist_self]
  · intro x y
    rw [← Real.dist_eq]
    exact dominates (le_max_left _ _)

end BCF
end
end

/- BrownianCrystallineFlow.Theorem11 -/
section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

noncomputable section
namespace BCF
variable {N : ℕ}

theorem uniformDataLimit {φ ψ f : Field N} {J : Solver N} {g : Force N}
    (hN : 2 ≤ N) (hφ : NormData φ) (hψ : NormData ψ) (hj : IsSolver φ J)
    (h₂ : CMNP.compare φ) (hcv : CMNP.converges φ ψ) (hg : LocalForce (polar ψ) g)
    (hf : UniformContinuous f) {w : Signal} (hw : GoodPath w) :
    ∃ U, HasLimit (polar ψ) J g f w U ∧ MeshStability (polar ψ) J g f w U := by
  obtain ⟨η,hη,hm,hz,he⟩ := hasModulus hψ.polar_norm hf
  exact meshForModulus hN hφ hψ hj h₂ hcv hg hf hη hm hz he hw

theorem theorem11 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : ℝ≥0 → Ω → ℝ) (β : ℝ) (φ ψ : Field N)
    (g : Force N) (E : Set (X N)) : Goal11 μ B β φ ψ g E := by
  exact reduce11_of_mesh μ B β φ ψ g E (mesh11 φ ψ g E) (canonical11 φ ψ g E β)

end BCF
end
end
