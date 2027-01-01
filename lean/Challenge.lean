module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import TauCeti.Analysis.BoundedVariation.BlowUp
public import TauCeti.Analysis.BoundedVariation.Countable
public import TauCeti.Analysis.BoundedVariation.DeGiorgi
public import TauCeti.Analysis.BoundedVariation.LevelSurface
public import TauCeti.Analysis.BoundedVariation.Rectifiable
public import TauCeti.Probability.BrownianMotion.WienerMeasure
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
public import TauCeti.Topology.Sets.OuterInnerLimit

/-!
# Brownian forcing and nonfattening in crystalline mean curvature flow

Theorems 1.1–1.5 of Marco Barchiesi's manuscript. Each is conditional on
three deterministic inputs from Chambolle, Morini, Novaga and Ponsiglione.
The first statement groups its quantifiers in `Goal11`. The remaining
statements give the path realization and flow map explicitly.
-/

@[expose] public section
set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace Metric
open scoped ENNReal NNReal Topology InnerProductSpace symmDiff

noncomputable section
namespace BCF

/-! ## Space, data and scheme -/

/-- Euclidean space of dimension N. -/
abbrev X (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Space-time with time in the nonnegative half-line. -/
abbrev Y (N : ℕ) := X N × ℝ≥0

/-- Real scalar field on space. -/
abbrev Field (N : ℕ) := X N → ℝ

/-- Spatially constant driving path indexed by nonnegative time. -/
abbrev Signal := ℝ≥0 → ℝ

/-- Spatially varying deterministic forcing, evaluated at nonnegative times. -/
abbrev Force (N : ℕ) := X N → ℝ → ℝ

/-- Resolvent operator applied to a time step and a scalar datum. -/
abbrev Solver (N : ℕ) := ℝ → Field N → Field N
variable {N : ℕ}

/-- Positive definiteness, absolute homogeneity and the triangle inequality. -/
def NormData (a : Field N) : Prop :=
  (∀ x, 0 ≤ a x) ∧ (∀ x, a x = 0 ↔ x = 0) ∧
  (∀ (r : ℝ) x, a (r • x) = |r| * a x) ∧ ∀ x y, a (x+y) ≤ a x + a y

/-- Polar norm, given by the support function of the unit ball. -/
def polar (a : Field N) (v : X N) : ℝ :=
  sSup {r | ∃ p, a p ≤ 1 ∧ r = ⟪p, v⟫_ℝ}

/-- Distance in the given norm, infinite for the empty set. -/
def ed (σ : Field N) (P : Set (X N)) (x : X N) : ℝ≥0∞ :=
  ⨅ y ∈ P, ENNReal.ofReal (σ (x - y))

/-- Signed distance of a proper phase, negative on its interior. -/
def sd (σ : Field N) (P : Set (X N)) (x : X N) : ℝ :=
  (ed σ P x).toReal - (ed σ Pᶜ x).toReal

/-- The phase and its complement are both nonempty. -/
def ProperPhase (P : Set (X N)) : Prop := P.Nonempty ∧ Pᶜ.Nonempty

/-- Proper regular closed set satisfying the absolute distance test (P). -/
def Initial (σ : Field N) (E : Set (X N)) : Prop :=
  ProperPhase E ∧ E = closure (interior E) ∧
  ∃ c d₀ : ℝ, 0 < c ∧ 0 < d₀ ∧ ∀ x, ∀ d : ℝ, 0 < d → d < d₀ →
    ∃ z, σ (z-x) ≤ d ∧ c*d ≤ |sd σ E z|

/-- Joint Lebesgue measurability on space and nonnegative time, up to null sets. -/
def Joint (g : Force N) : Prop :=
  AEMeasurable (Function.uncurry g)
    ((volume.prod volume).restrict (univ ×ˢ Ici (0 : ℝ)))

/-- At this time, G bounds the forcing and M bounds its spatial Lipschitz constant. -/
def Bounds (σ : Field N) (g : Force N) (G M t : ℝ) : Prop :=
  (∀ x, |g x t| ≤ G) ∧ ∀ x y, |g x t - g y t| ≤ M * σ (x-y)

/-- Joint measurability and uniform bounds at almost every time on each finite horizon. -/
def LocalForce (σ : Field N) (g : Force N) : Prop :=
  Joint g ∧ ∀ T : ℝ, 0 < T → ∃ G M : ℝ, 0 ≤ G ∧ 0 ≤ M ∧
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Bounds σ g G M t

/-- Continuous driving signal starting at zero. -/
def GoodPath (w : Signal) : Prop := Continuous w ∧ w 0 = 0

/-- Global Lipschitz continuity with some finite constant. -/
def Lip (u : Field N) : Prop := ∃ L, LipschitzWith L u

/-- Measurable up to null sets and essentially bounded on each compact set. -/
def LocalData (F : Field N) : Prop :=
  AEMeasurable F volume ∧ ∀ K : Set (X N), IsCompact K →
    ∃ b : ℝ, ∀ᵐ x ∂(volume.restrict K), |F x| ≤ b

open scoped ContDiff in

/-- Lipschitz solution of the weak resolvent equation with a polar-bounded calibrating field. -/
def Resolves (φ : Field N) (h : ℝ) (F u : Field N) : Prop :=
  Lip u ∧ ∃ z : X N → X N, AEMeasurable z volume ∧
    (∀ᵐ x ∂volume, polar φ (z x) ≤ 1 ∧
      ⟪z x, gradient u x⟫_ℝ = φ (gradient u x)) ∧
    ∀ η : Field N, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∫ x, ((u x - F x) * η x + h * ⟪z x, gradient η x⟫_ℝ)) = 0

/-- The operator solves the resolvent for every positive step and Lipschitz datum. -/
def IsSolver (φ : Field N) (J : Solver N) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ F, Lip F → Resolves φ h F (J h F)

/-- CMNP Proposition 3.1. Existence for globally Lipschitz data on the whole space. -/
def CMNP.existsLip (φ : Field N) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ F, Lip F → ∃ u, Resolves φ h F u

/-- CMNP Proposition 3.1. Almost everywhere order for solutions with locally essentially bounded data. -/
def CMNP.compare (φ : Field N) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ F L u v : Field N, LocalData F → LocalData L →
    Resolves φ h F u → Resolves φ h L v → (∀ᵐ x ∂volume, F x ≤ L x) →
    ∀ᵐ x ∂volume, u x ≤ v x

/-- Apply the resolvent to signed distance plus integrated forcing, then add the path increment. -/
def update (σ : Field N) (J : Solver N) (g : Force N) (w : Signal)
    (h : ℝ) (j : ℕ) (P : Set (X N)) (x : X N) : ℝ :=
  J h (fun y => sd σ P y + ∫ s in (j:ℝ)*h..((j:ℝ)+1)*h, g y s) x +
    (w (((j:ℝ)+1)*h).toNNReal - w ((j:ℝ)*h).toNNReal)

open Classical in
/-- The closed threshold update, with the empty and full phases absorbing. -/
def closedStep (σ : Field N) (J : Solver N) (g : Force N) (w : Signal)
    (h : ℝ) (j : ℕ) (P : Set (X N)) : Set (X N) :=
  if ProperPhase P then {x | update σ J g w h j P x ≤ 0} else P

/-- Iterates of the closed scheme starting at a specified sublevel of the initial datum. -/
def closedPhase (σ : Field N) (J : Solver N) (g : Force N) (f : Field N) (w : Signal)
    (h l : ℝ) : ℕ → Set (X N) :=
  Nat.rec {x | f x ≤ l} (closedStep σ J g w h)

/-- Levels whose discrete phase contains the point at the last completed time step. -/
def levels (σ : Field N) (J : Solver N) (g : Force N) (f : Field N) (w : Signal)
    (h : ℝ) (p : Y N) : Set ℝ :=
  {l | p.1 ∈ closedPhase σ J g f w h l ⌊(p.2 : ℝ) / h⌋₊}

/-- Continuous locally uniform limit of the infimum of levels as the step tends to zero. -/
def HasLimit (σ : Field N) (J : Solver N) (g : Force N) (f : Field N)
    (w : Signal) (U : Y N → ℝ) : Prop :=
  Continuous U ∧ TendstoLocallyUniformly (fun h p => sInf (levels σ J g f w h p)) U (𝓝[>] 0)

/-- CMNP Theorem 5.7(i). Convergence for zero signal and globally controlled forcing. -/
def CMNP.converges (φ ψ : Field N) : Prop :=
  ∀ J, IsSolver φ J → ∀ g : Force N, Joint g →
    (∃ G M : ℝ, 0 ≤ G ∧ 0 < M ∧
      ∀ᵐ t ∂(volume.restrict (Ioi 0)), Bounds (polar ψ) g G M t) →
    ∀ f : Field N, UniformContinuous f →
      ∃ U, HasLimit (polar ψ) J g f (fun _ => 0) U

/-- Measurable choices up to null sets between strict and closed updates at each step. -/
def Allowed (σ : Field N) (J : Solver N) (g : Force N) (f : Field N)
    (w : Signal) (h : ℝ) (P : ℕ → Set (X N)) : Prop :=
  P 0 = {x | f x ≤ 0} ∧ (∀ j, NullMeasurableSet (P j) volume) ∧
  ∀ j, (¬ProperPhase (P j) → P (j+1) = P j) ∧
    (ProperPhase (P j) →
      {x | update σ J g w h j (P j) x < 0} ⊆ P (j+1) ∧
      P (j+1) ⊆ {x | update σ J g w h j (P j) x ≤ 0})

/-- Space-time track of the nth discrete evolution, constant between time steps. -/
def Tracks (h : ℕ → ℝ) (P : ℕ → ℕ → Set (X N)) (n : ℕ) : Set (Y N) :=
  {p | p.1 ∈ P n ⌊(p.2 : ℝ) / h n⌋₊}

/-- The zero set has empty spatial interior simultaneously at all positive times. -/
def NoInterior (U : Y N → ℝ) : Prop :=
  ∀ t : ℝ≥0, 0 < t → interior {x | U (x,t) = 0} = ∅

/-- Both weak sign sets are the respective closures of the strict sign sets. -/
def Closures {Z : Type*} [TopologicalSpace Z] (u : Z → ℝ) : Prop :=
  closure {x | u x < 0} = {x | u x ≤ 0} ∧ closure {x | 0 < u x} = {x | 0 ≤ u x}

/-- Kuratowski limits of tracks and complements for all vanishing meshes and approximating signals. -/
def BothLimits (σ : Field N) (J : Solver N) (g : Force N) (f : Field N)
    (w : Signal) (U : Y N → ℝ) : Prop :=
  ∀ (h : ℕ → ℝ) (v : ℕ → Signal) (P : ℕ → ℕ → Set (X N)),
    (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
    (∀ n, GoodPath (v n)) → TendstoLocallyUniformly v w atTop →
    (∀ n, Allowed σ J g f (v n) (h n) (P n)) →
    TauCeti.IsKuratowskiLimit atTop (Tracks h P) {p | U p ≤ 0} ∧
    TauCeti.IsKuratowskiLimit atTop (fun n => (Tracks h P n)ᶜ) {p | 0 ≤ U p}

/-- Both closure identities on the spatial slice at one time. -/
def Slice (U : Y N → ℝ) (t : ℝ≥0) : Prop := Closures (fun x => U (x,t))

/-- At most countably many positive times fail a spatial closure identity. -/
def CountableFailures (U : Y N → ℝ) : Prop :=
  {t : ℝ≥0 | 0 < t ∧ ¬Slice U t}.Countable

/-- Well-defined discrete level infima, convergence and the prescribed initial trace. -/
def Evolution (σ : Field N) (J : Solver N) (g : Force N) (f : Field N)
    (w : Signal) (U : Y N → ℝ) : Prop :=
  (∀ h : ℝ, 0 < h → ∀ p, (levels σ J g f w h p).Nonempty ∧ BddBelow (levels σ J g f w h p)) ∧
  HasLimit σ J g f w U ∧ ∀ x, U (x,0) = f x

/-- The complete conditional assertion of Theorem 1.1 with separate simultaneous and fixed-time events. -/
def Goal11 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℝ≥0 → Ω → ℝ) (β : ℝ) (φ ψ : Field N) (g : Force N) (E : Set (X N)) : Prop :=
  2 ≤ N → NormData φ → NormData ψ → LocalForce (polar ψ) g → Initial (polar ψ) E →
  IsBrownianReal B μ → 0 < β →
  CMNP.existsLip φ → CMNP.compare φ → CMNP.converges φ ψ →
  let σ := polar ψ
  let f := sd σ E
  let w := fun ξ t => β * B t ξ
  (∃ J, IsSolver φ J) ∧
    ∀ J, IsSolver φ J →
    ∃ U : Ω → C(Y N, ℝ), StronglyMeasurable U ∧
      (∃ A : Set Ω, MeasurableSet A ∧ μ A = 1 ∧ ∀ ξ ∈ A,
        GoodPath (w ξ) ∧ Evolution σ J g f (w ξ) (U ξ) ∧
        NoInterior (U ξ) ∧ Closures (U ξ) ∧ BothLimits σ J g f (w ξ) (U ξ) ∧
        CountableFailures (U ξ)) ∧
      ∀ t : ℝ≥0, 0 < t → ∀ᵐ ξ ∂μ, Slice (U ξ) t

/-! ## Continuous paths and the Gaussian scale -/

/-- Continuous real paths on the nonnegative half-line with the compact-open topology. -/
abbrev PathSpace := C(ℝ≥0, ℝ)

/-- Map from a signal to a continuous space-time function. -/
abbrev FlowMap (N : ℕ) := PathSpace → C(Y N, ℝ)

/-- Exponential weight from the forcing Lipschitz bound between times s and t. -/
def mWeight (M t s : ℝ) : ℝ := Real.exp (-(M * (t - s)))

/-- L² norm of the exponential weight on the time interval from zero to t. -/
def cWeight (M : ℝ) (t : ℝ≥0) : ℝ :=
  Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (mWeight M t s)^2)

/-- An extended threshold is constant infinite or finite with spatial Lipschitz bound 1/k. -/
def CutCases (σ : Field N) (k : ℝ) (q : X N → EReal) : Prop :=
  (∀ x, q x = ⊤) ∨ (∀ x, q x = ⊥) ∨
    ∃ r : Field N, (∀ x, q x = (r x : EReal)) ∧
      ∀ x y, |r x - r y| ≤ σ (x-y) / k

/-- A finite real threshold tending to negative infinity at spatial infinity. -/
def DecayingCut (q : X N → EReal) : Prop :=
  ∃ r : Field N, (∀ x, q x = (r x : EReal)) ∧ Tendsto r (cocompact (X N)) atBot

/-! ## Geometry and probabilities of the two phases -/

/-- Reduced boundary of a phase in the whole space. -/
def red (E : Set (X N)) : Set (X N) := reducedBoundary volume ⊤ E

/-- Locally integrable indicator and finite perimeter on a neighborhood of each compact set. -/
def localPerimeter (E : Set (X N)) : Prop :=
  LocallyIntegrableOn (E.indicator (1 : X N → ℝ)) (univ : Set (X N)) volume ∧
  ∀ K : Set (X N), IsCompact K → ∃ U : Opens (X N), K ⊆ U ∧ perimeter volume U E ≠ ∞

/-- Locally finite perimeter and rectifiable frontier agreeing with the reduced boundary up to null sets. -/
def regularBoundary (E : Set (X N)) : Prop :=
  localPerimeter E ∧ red E ⊆ frontier E ∧
    CountablyRectifiable (N - 1) (frontier E) ∧
      μHE[N - 1] (frontier E ∆ red E) = 0

/-- Surface integral of the mobility norm of the outer normal over the reduced boundary in O. -/
def anisoPerimeter (ψ : Field N) (E O : Set (X N)) : ℝ≥0∞ :=
  ∫⁻ x in O ∩ red E, ENNReal.ofReal (ψ (outerNormal volume ⊤ E x)) ∂μHE[N - 1]

/-- Standard normal cumulative distribution function on the extended real line. -/
def gaussCDF (u : EReal) : ℝ := (gaussianReal 0 1).real {a : ℝ | (a : EReal) ≤ u}

/-- Probability that the random phase contains the given point. -/
def occupation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → Set (X N)) (x : X N) : ℝ := μ.real {ω | x ∈ F ω}

/-- Measurability and the Gaussian profile and volume bounds on mean perimeter in every open set. -/
def perimeterBounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ψ : Field N) (k : ℝ) (F : Ω → Set (X N)) : Prop :=
  ∀ O : Set (X N), IsOpen O →
    AEMeasurable (fun ω => anisoPerimeter ψ (F ω) O) μ ∧
    (∫⁻ ω, anisoPerimeter ψ (F ω) O ∂μ) ≤
      ENNReal.ofReal k⁻¹ *
        ∫⁻ x in O, ENNReal.ofReal (Probability.gaussianIsoperimetricProfile (occupation μ F x)) ∧
    ENNReal.ofReal k⁻¹ *
        (∫⁻ x in O, ENNReal.ofReal (Probability.gaussianIsoperimetricProfile (occupation μ F x))) ≤
      volume O / ENNReal.ofReal (Real.sqrt (2 * Real.pi) * k)

/-- Constant endpoint probability or a finite Gaussian quantile with Lipschitz bound 1/k. -/
def profileBounds (σ : Field N) (k : ℝ) (p : Field N) : Prop :=
  (∀ x, p x = 0) ∨ (∀ x, p x = 1) ∨
    ((∀ x, 0 < p x ∧ p x < 1) ∧ ∀ x y,
      |(gaussianReal 0 1).quantile (p x) - (gaussianReal 0 1).quantile (p y)| ≤ σ (x-y) / k)

/-- Measurable event and probability bound for a closed ball meeting the frontier. -/
def tubeBounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (σ : Field N) (k : ℝ) (F : Ω → Set (X N)) : Prop :=
  ∀ (x : X N) (r : ℝ), 0 ≤ r →
    MeasurableSet {ω | ed σ (frontier (F ω)) x ≤ ENNReal.ofReal r} ∧
    μ.real {ω | ed σ (frontier (F ω)) x ≤ ENNReal.ofReal r} ≤
      2 * cdf (gaussianReal 0 1) (r/k) - 1

/-! ## The full front at a deterministic time -/

/-- The whole zero set is the common rectifiable frontier, with zero volume and equal phase perimeters. -/
def WholeGeometry (ψ v : Field N) : Prop :=
  let Γ := {x | v x = 0}
  let L := {x | v x < 0}
  let R := {x | v x ≤ 0}
  Γ = frontier L ∧ Γ = frontier R ∧
  regularBoundary L ∧ regularBoundary R ∧
  CountablyRectifiable (N - 1) Γ ∧
  μHE[N - 1] (Γ ∆ red L) = 0 ∧ μHE[N - 1] (Γ ∆ red R) = 0 ∧
  volume Γ = 0 ∧ L =ᵐ[volume] R ∧
  (∀ U : Opens (X N), perimeter volume U L = perimeter volume U R) ∧
  ∀ O : Set (X N), anisoPerimeter ψ L O = anisoPerimeter ψ R O

/-- One independent standard normal level represents both phases and the front simultaneously in space. -/
def CommonLevel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (σ : Field N) (k : ℝ) (E : Set (X N)) (V : Ω → Field N) : Prop :=
  ∃ (ν : Measure PathSpace) (Z : Ω → PathSpace) (A : Ω → ℝ)
      (q : PathSpace → X N → EReal),
    IsProbabilityMeasure ν ∧
    HasLaw (fun ω => (Z ω, A ω)) (ν.prod (gaussianReal 0 1)) μ ∧
    Measurable (fun p : PathSpace × X N => q p.1 p.2) ∧
    (∀ z, CutCases σ k (q z)) ∧ (Bornology.IsBounded E → ∀ z, DecayingCut (q z)) ∧
    (∀ᵐ ω ∂μ, ∀ x,
      (V ω x < 0 ↔ (A ω : EReal) < q (Z ω) x) ∧
      (V ω x ≤ 0 ↔ (A ω : EReal) ≤ q (Z ω) x) ∧
      (V ω x = 0 ↔ q (Z ω) x = (A ω : EReal))) ∧
    ∀ x, occupation μ (fun ω => {y | V ω y < 0}) x = ∫ z, gaussCDF (q z x) ∂ν

/-- Almost sure geometry at fixed time, identical occupation probabilities and a tube bound for the front. -/
def FrontAt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ψ : Field N) (k : ℝ) (V : Ω → Field N) : Prop :=
  (∀ᵐ ω ∂μ, WholeGeometry ψ (V ω)) ∧
  occupation μ (fun ω => {x | V ω x < 0}) = occupation μ (fun ω => {x | V ω x ≤ 0}) ∧
  ∀ (x : X N) (r : ℝ), 0 ≤ r →
    MeasurableSet {ω | ed (polar ψ) {y | V ω y = 0} x ≤ ENNReal.ofReal r} ∧
    μ.real {ω | ed (polar ψ) {y | V ω y = 0} x ≤ ENNReal.ofReal r} ≤
      2 * cdf (gaussianReal 0 1) (r/k) - 1

/-- Strictly intermediate occupation, integrable profile and finite mean and almost sure total perimeter. -/
def TotalEstimate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ψ : Field N) (k : ℝ) (F : Ω → Set (X N)) : Prop :=
  let p := occupation μ F
  let I := Probability.gaussianIsoperimetricProfile
  Measurable p ∧ (∀ x, 0 < p x ∧ p x < 1) ∧ Integrable (fun x => I (p x)) volume ∧
  AEMeasurable (fun ω => anisoPerimeter ψ (F ω) univ) μ ∧
  (∫⁻ ω, anisoPerimeter ψ (F ω) univ ∂μ) ≤
    ENNReal.ofReal k⁻¹ * ∫⁻ x, ENNReal.ofReal (I (p x)) ∧
  ENNReal.ofReal k⁻¹ * (∫⁻ x, ENNReal.ofReal (I (p x))) < ∞ ∧
  (∫⁻ ω, anisoPerimeter ψ (F ω) univ ∂μ) < ∞ ∧
  ∀ᵐ ω ∂μ, anisoPerimeter ψ (F ω) univ < ∞

/-- Normal upper bounds for occupation and its isoperimetric profile outside a ball. -/
def GaussianTail (σ p : Field N) (C D : ℝ) : Prop :=
  ∀ x, p x ≤ cdf (gaussianReal 0 1) ((C - σ x) / D) ∧
  (C ≤ σ x → p x ≤ 1 / 2 ∧
    Probability.gaussianIsoperimetricProfile (p x) ≤ gaussianPDFReal 0 1 ((C - σ x) / D))

/-! ## Exceptional times and extinction -/

/-- Positive times at which the zero set has positive spatial volume. -/
def positiveTimes (U : Y N → ℝ) : Set ℝ :=
  {t | 0 < t ∧ 0 < volume {x | U (x,t.toNNReal) = 0}}

/-- Times in a closed interval with local front volume at least the prescribed threshold. -/
def timesIn (U : Y N → ℝ) (Q : Set (X N)) (a b η : ℝ) : Set ℝ :=
  {t | t ∈ Icc a b ∧ ENNReal.ofReal η ≤ volume (Q ∩ {x | U (x,t.toNNReal) = 0})}

/-- First positive time with empty negative phase, interpreted as an infimum with empty infimum infinite. -/
def lifetime (U : Y N → ℝ) : ℝ≥0∞ :=
  ⨅ t : ℝ≥0, ⨅ (_ : 0 < t), ⨅ (_ : ∀ x, 0 ≤ U (x,t)), (t : ℝ≥0∞)

/-- The lifetime lies above s and at or below t. -/
def lifetimeWindow {Ω : Type*} (T : Ω → ℝ≥0∞) (s t : ℝ≥0) : Set Ω :=
  {ω | (s : ℝ≥0∞) < T ω ∧ T ω ≤ (t : ℝ≥0∞)}

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Local one-half Hölder continuity of the lifetime distribution on positive times. -/
def LifetimeRegular (μ : Measure Ω) (T : Ω → ℝ≥0∞) : Prop :=
  ∀ a b : ℝ≥0, 0 < a → a < b → ∃ K : ℝ, 0 ≤ K ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |μ.real {ω | T ω ≤ (t : ℝ≥0∞)} - μ.real {ω | T ω ≤ (s : ℝ≥0∞)}| ≤
        K * Real.sqrt |(t : ℝ) - (s : ℝ)|

/-- Positive lifetime, regular distribution and a quantitative bound for each positive time window. -/
def ForcedLifetime (μ : Measure Ω) (T : Ω → ℝ≥0∞)
    (σ : Field N) (g : Force N) (β c C : ℝ) : Prop :=
  (∀ᵐ ω ∂μ, 0 < T ω) ∧ LifetimeRegular μ T ∧
    ∀ s t : ℝ≥0, 0 < s → s < t → ∀ G M : ℝ, 0 ≤ G → 0 ≤ M →
      (∀ᵐ u ∂(volume.restrict (Icc 0 (t : ℝ))), Bounds σ g G M u) →
      μ.real (lifetimeWindow T s t) ≤ C / (β * cWeight M s * Real.sqrt (2 * Real.pi)) *
        (8 * Real.sqrt (((t : ℝ) - s) * ((N : ℝ) / c + β^2 / c^2)) +
          4 * G * ((t : ℝ) - s) / c)

/-- Almost sure finiteness and a scale-invariant time window bound without deterministic forcing. -/
def UnforcedLifetime (μ : Measure Ω) (T : Ω → ℝ≥0∞) (n : ℕ) (β c C : ℝ) : Prop :=
  (∀ᵐ ω ∂μ, T ω < ∞) ∧ ∀ s t : ℝ≥0, 0 < s → s < t →
    μ.real (lifetimeWindow T s t) ≤
      8 * C / Real.sqrt (2 * Real.pi) *
      Real.sqrt ((n : ℝ) / (β^2 * c) + 1 / c^2) *
      Real.sqrt (((t : ℝ) - s) / s)

/-- Gamma survival bounds and the exact positive moment threshold for natural mobility without forcing. -/
def NaturalLifetime (μ : Measure Ω) (T : Ω → ℝ≥0∞) (ρ : Field N)
    (E : Set (X N)) (β : ℝ) : Prop :=
  let α : ℝ := 1 / 2 + ((N : ℝ) - 1) / β^2
  (∀ (x y : X N) (r R : ℝ), 0 < r →
    {z | ρ (z-x) ≤ r} ⊆ E → E ⊆ {z | ρ (z-y) ≤ R} →
    ∀ t : ℝ≥0, 0 < t →
      gammaMeasure α 1 (Iio (r^2 / (2 * β^2 * (t : ℝ)))) ≤ μ {ω | (t : ℝ≥0∞) < T ω} ∧
      μ {ω | (t : ℝ≥0∞) < T ω} ≤ gammaMeasure α 1 (Iio (R^2 / (2 * β^2 * (t : ℝ))))) ∧
    ∀ p : ℝ, 0 < p → ((∫⁻ ω, (T ω) ^ p ∂μ) < ∞ ↔ p < α)

end BCF
end

/-! ## The five comparisons -/
namespace BCF
variable {N : ℕ}

/-- Theorem 1.1. Nonfattening, closure identities and convergence for every admissible approximation. -/
theorem theorem11 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : ℝ≥0 → Ω → ℝ) (β : ℝ) (φ ψ : Field N)
    (g : Force N) (E : Set (X N)) : Goal11 μ B β φ ψ g E := by
  sorry

/-- Theorem 1.2. Fixed-time boundary, perimeter, tube and occupation bounds for general initial data. -/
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
  sorry

/-- Theorem 1.3. Whole-front geometry, common random level and global estimates for bounded initial sets. -/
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
  sorry

/-- Theorem 1.4. Dimension and local Hausdorff measure bounds for times of positive front volume. -/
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
  sorry

/-- Theorem 1.5. Lifetime distribution, window estimates, gamma bounds and exact moment threshold. -/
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
  sorry

end BCF
