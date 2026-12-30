-- Load private proof bodies for the transitive dependency checks below.
import HodgeConjecture.MathlibCompat.DeclarationDependencies
import HodgeConjecture.Realization.Etale.QuadricScalarExtension
import HodgeConjecture.Realization.Etale.QuadricProjector
import HodgeConjecture.Realization.Etale.QuadricSmallSite
import HodgeConjecture.Realization.Etale.QuadricKummerComparison
import HodgeConjecture.Realization.Etale.PlaneObstruction
import HodgeConjecture.Realization.Etale.SignedChart
import HodgeConjecture.Realization.Etale.RationalChartKernel
import HodgeConjecture.Realization.Etale.KummerSign
import HodgeConjecture.Realization.Betti.QuadricRulingTransport
import HodgeConjecture.Realization.Betti.QuadricResidualTransport
import HodgeConjecture.Realization.QuadricCommonFixed
import HodgeConjecture.Realization.Betti.QuadricRestricted
import Lean.Util.CollectAxioms

/-!
Regression examples and axiom audit for the quadric specialization, its
two graph tests and the comparison with the split Chow operators. Check
each public definition and theorem from the focused modules by name.
Audit the geometric kernel and the projected cycle map separately from
the full comparison using the ambient ruling identification.
-/

section

set_option autoImplicit false

section

open HodgeConjecture CategoryTheory
open ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineConjugation (pointMap)
open QuadricRulingHomology QuadricSpecialization QuadricReflection

-- The generator vanishes, its graph evaluation does not.
example : sp (horizontal - vertical) = 0 ∧
    SingularHomologyEvaluation.evaluation ProductSpace 2 delta (horizontal - vertical) = -2 := by
  rw [← vanishingCycle_eq]
  exact ⟨sp_vanishingCycle, evaluation_delta_vanishingCycle⟩

-- The invariant sum survives even though it restricts to zero on the graph.
example : test pointMap (firstClass + secondClass) = 0 ∧
    sp (rulings (firstClass + secondClass)) ≠ 0 := by
  rw [Ne, specialize_zero_iff]
  simp

-- Reversing the orientation reverses the coefficient.
example : test pointMap (firstClass - secondClass) = 2 := by
  rw [← neg_sub secondClass, ← delta_eq, map_neg, delta_pairing, neg_neg]

-- The same kernel comes from a genuine singular pushforward and the two-label test.
example (z : ProductH2) :
    QuadricSquareFiber.comparison 0 z = 0 ↔
      QuadricComparison.diagonalProjector (QuadricComparison.tests z) = 0 :=
  (square_comparison z).symm.trans (QuadricComparison.vanishes_iff z)

-- The two products on the off-diagonal cycle have different outputs.
example : QuadricCollision.off * QuadricCollision.off = 1 ∧
    QuadricCollision.select QuadricCollision.off = 0 ∧
    QuadricCollision.off ∉ LinearMap.range QuadricComparison.tests :=
  ⟨QuadricCollision.off_square, QuadricCollision.select_off, QuadricComparison.off_not_in_range⟩

/- Transport acts on nonzero raw cycles and Thom lifts. Algebraicity
is established separately by passing to the ordinary Chow quotient. -/
open QuadricRulingRepresentatives QuadricRulingTransport QuadricRulingPush
  QuadricSheetExchange ProjectiveLineProductChowFiberRealization in
example (x : QuadricCollision.Pairs) :
    cycle (exchange x) = cyclePush (cycle x) ∧
    lift (exchange x) = swapSupported (lift x) ∧
    ordinaryChowCycleClass (chow x) = betti x :=
  ⟨cycle_exchange x, lift_exchange x, QuadricRulingRepresentatives.chow_square x⟩

open QuadricRulingRepresentatives QuadricRulingTransport SplitResidualProbes in
example :
    test pointMap (betti (cubic ℂ false true)) = -2 ∧
    sp (rulings (betti (cubic ℂ false true))) = 0 ∧
    sp (rulings (betti (quadratic ℂ false true))) ≠ 0 :=
  ⟨cubic_graph_test,cubic_specialization.2,quadratic_specialization⟩

open QuadricRulingRepresentatives QuadricRulingTransport in
example (x : Plane) : fromGraphs (betti x.val) = x.val :=
  (fromGraphs_betti x.val).trans ((QuadricResidualPairs.residual_fixed_iff _).mpr x.property)

open QuadricRulingRepresentatives QuadricRulingTransport in
example (z : ProductH2) :
    betti (fromGraphs z) = z ∧
    cycle (fromGraphs z) = ProjectiveLineProductFiberPairedWitness.fiberCycle z :=
  ⟨realize_fromGraphs z, cycle_fromGraphs z⟩

-- The comparison holds even with a nonzero kernel and a proper cycle image.
-- Here the model cycle map and both projectors are projection to the first axis.
open LinearMap in
example :
    let Q : Module.End ℚ (ℚ × ℚ) := (inl ℚ ℚ ℚ).comp (fst ℚ ℚ ℚ)
    (ker (1 - Q) = range Q ∧ range Q = (range Q).map Q) ∧
      ¬ Function.Injective Q ∧ ¬ Function.Surjective Q := by
  intro Q
  have h : IsIdempotentElem Q := by
    apply LinearMap.ext
    intro x
    rfl
  refine ⟨⟨(LinearMap.IsIdempotentElem.range_eq_ker_one_sub h).symm,
    (ResidualTransport.range_eq_map_iff h (cl := Q) (P := Q) (fun _ ↦ rfl)).mpr le_rfl⟩,
    fun hi ↦ ?_, fun hs ↦ ?_⟩
  · have eq := hi (show Q (0, 1) = Q (0, 0) from rfl)
    exact one_ne_zero (congrArg Prod.snd eq : (1 : ℚ) = 0)
  · obtain ⟨x, hx⟩ := hs (0, 1)
    exact zero_ne_one (congrArg Prod.snd hx : (0 : ℚ) = 1)

-- A zero cycle map also commutes, but misses every nonzero projected class.
open LinearMap in
example {V : Type*} [AddCommGroup V] [Module ℚ V] {Q : Module.End ℚ V}
    (hQ : IsIdempotentElem Q) (hne : Q ≠ 0) :
    ker (1 - Q) ≠ (range Q).map (0 : Module.End ℚ V) := by
  have h : ∀ v, (0 : Module.End ℚ V) (Q v) = Q ((0 : Module.End ℚ V) v) := by simp
  rw [← LinearMap.IsIdempotentElem.range_eq_ker_one_sub hQ, Ne,
    ResidualTransport.range_eq_map_iff hQ h]
  simpa [LinearMap.range_eq_bot] using hne

open InvolutionSplitting QuadricResidualTransport ProjectiveLineProductChowFiberRealization in
example :
    LinearMap.ker sp = (LinearMap.range (sign QuadricRulingPush.push)).map
      (rulings.toLinearMap.comp ordinaryChowCycleClass) :=
  sp_comparison.1.trans sp_comparison.2

-- Vanishing modulo cycle classes on the projected part.
open InvolutionSplitting QuadricResidualTransport ProjectiveLineProductChowFiberRealization in
example : (LinearMap.range ordinaryChowCycleClass).mkQ.comp (sign swap) = 0 :=
  (ResidualTransport.ker_eq_map_iff (projections swap_involutive).2.1 square
    specialize_comparison.1).mp (specialize_comparison.1.trans specialize_comparison.2)

-- The reverse inclusion fails on the full plane and holds after projection.
open QuadricRulingRepresentatives QuadricResidualTransport InvolutionSplitting in
example :
    ¬ Plane.map betti ≤ LinearMap.ker specialize ∧
      (Submodule.span ℚ {QuadricResidualPairs.alt}).map betti =
        (SplitResidualProbes.residual ℂ Bool).map ((sign swap).comp betti) := by
  refine ⟨full_not_le_kernel, ?_⟩
  rw [projected_image, ← alternating_source]
  exact (restricted_image _).symm

-- The ordinary cycle map realizes both directed edges after projection.
open QuadricRulingRepresentatives QuadricResidualTransport InvolutionSplitting
  ProjectiveLineProductChowFiberRealization in
example : SplitResidualObstruction.Vanishes ℂ ordinaryChowCycleClass ((sign swap).comp betti) :=
  (kernel_iff_vanishes _).mp (specialize_comparison.1.le.trans coverage)

-- The known algebraic line and the surviving direction both matter.
open QuadricCoverage in
example : delta ∉ Submodule.span ℚ {firstClass + secondClass} ∧
    ⊤ ≤ Submodule.span ℚ {firstClass + secondClass} ⊔ LinearMap.ker specialize :=
  ⟨signed_outside, specialization_cover⟩

-- One class descending from the cone cannot escape the ruling-sum test.
open QuadricCoverage in
example : IsCompl (Submodule.span ℚ {horizontal + vertical}) (LinearMap.ker sp) :=
  homology_split

open AlgebraicGeometry ProjectiveLineProductChowFiberRealization in
example : GeometricHodge.At (projectiveLineProductStructureMorphism ℂ) 2 1
    ordinaryChowCycleClass :=
  QuadricHodgeTarget.target

-- The sums can agree even if one specialization loses more than its variation.
open CommonFixed LinearMap in
example :
    let S : Bool → Module.End ℚ ℚ := fun _ ↦ 0
    let U : Bool → Module.End ℚ ℚ := fun b ↦ if b then 1 else 0
    fixedDual U = (⨅ i, range (S i).dualMap) ∧
      ker (S true) ≠ range (1 - U true) := by
  intro S U
  constructor
  · rw [fixedDual_eq_pullbacks_iff (F := fun _ : Bool ↦ ℚ) U S]
    simp [variations, S, U, iSup_bool_eq, show range (1 : Module.End ℚ ℚ) = ⊤ from range_id]
  · simp [S, U]

-- Actual split Chow on three labels. Either single flip misses an edge,
-- whereas flipping labels zero and one separately detects every edge.
open CommonFixed SplitCommonFixed SplitResidualProbes in
example :
    (∀ a : Fin 3, fixedDual (action ℚ (fun _ : Unit ↦ SplitDiagonalAction.flip a)) ≠
      LinearMap.range (restrictDiagonal ℚ (Fin 3)).dualMap) ∧
    fixedDual (action ℚ (fun b : Bool ↦ SplitDiagonalAction.flip (if b then (1 : Fin 3) else 0))) =
      LinearMap.range (restrictDiagonal ℚ (Fin 3)).dualMap := by
  constructor
  · intro a
    rw [Ne, flips_iff ℚ (fun _ : Unit ↦ a)]
    revert a
    decide
  · rw [flips_iff ℚ (fun b : Bool ↦ if b then (1 : Fin 3) else 0)]
    decide

-- A single known class initiates a genuine step to a second direction.
open CommonFixed in
example {V A : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup A] [Module ℚ A]
    (T : Bool → Module.End ℚ V) (δ : Bool → V) (ℓ : Bool → Module.Dual ℚ V)
    (hT : ∀ i x, T i x = x + ℓ i x • δ i)
    (cl : A →ₗ[ℚ] V) (P : Bool → Module.End ℚ A)
    (square : ∀ i a, cl (P i a) = T i (cl a))
    (a : A) (ha : ℓ false (cl a) ≠ 0) (hstep : ℓ true (δ false) ≠ 0) :
    variations T ≤ LinearMap.range cl := by
  apply variations_le_range T δ ℓ hT cl P square
  intro j
  refine ⟨false, a, ha, ?_⟩
  cases j
  · exact .refl
  · exact .single hstep

open AlgebraicGeometry ProjectiveLineProductChowFiberRealization in
example : GeometricHodge.At (projectiveLineProductStructureMorphism ℂ) 2 1
    ordinaryChowCycleClass :=
  QuadricCommonFixed.target

-- A different map per edge always works here. A single simultaneous
-- factor would force the nonzero difference to be zero for the zero map.
open QuadricRulingRepresentatives SplitResidualProbes SplitResidualObstruction in
example :
    let c : Module.End ℚ ProductH2 := 0
    let w := test (𝟙 Line)
    (∀ i j : Bool, i ≠ j → ∃ g : ℚ →ₗ[ℚ] ProductH2 ⧸ LinearMap.range c,
      obstruction ℂ c betti (edge ℂ i j) = g (w (betti (edge ℂ i j)))) ∧
    ¬ ∃ g : ℚ →ₗ[ℚ] ProductH2 ⧸ LinearMap.range c, ∀ i j : Bool, i ≠ j →
      obstruction ℂ c betti (edge ℂ i j) = g (w (betti (edge ℂ i j))) := by
  intro c w
  constructor
  · intro i j hij
    have h : w (betti (edge ℂ i j)) = 1 := by
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact QuadricRestricted.cancellation.1
      · exact QuadricRestricted.cancellation.2.1
      · exact (hij rfl).elim
    refine ⟨(LinearMap.id : Module.End ℚ ℚ).smulRight (obstruction ℂ c betti (edge ℂ i j)), ?_⟩
    rw [h, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
  · rw [← le_iff_edge_factor ℂ c betti w]
    intro h
    have hx : cubic ℂ false true ∈ residual ℂ Bool := by
      rw [cubic_eq ℂ (by decide : false ≠ true)]
      exact (residual ℂ Bool).sub_mem
        (SplitDiagonalAction.edge_mem_residual ℂ (by decide : true ≠ false))
        (SplitDiagonalAction.edge_mem_residual ℂ (by decide : false ≠ true))
    have hz := h ⟨⟨_, hx, rfl⟩, QuadricRestricted.cancellation.2.2.2⟩
    rw [show c = 0 from rfl, LinearMap.range_zero, Submodule.mem_bot] at hz
    exact QuadricRestricted.cancellation.2.2.1 hz

open QuadricRulingRepresentatives SplitResidualObstruction RestrictedVariations
  ProjectiveLineProductChowFiberRealization in
example : Vanishes ℂ ordinaryChowCycleClass
    ((correct (test (𝟙 Line)) QuadricRestricted.liftReading).comp betti) :=
  QuadricRestricted.corrected_vanishes

end

section

open HodgeConjecture AlgebraicGeometry CategoryTheory
open QuadricEtale

-- Scheme fixed locus and the existing shrinking sphere.
example {T : Scheme.{0}} (x : T ⟶ projectiveLineProduct ℂ) :
    x ≫ (QuadricFixedDiagonal.exchange ℂ).hom = x ↔
      ∃! y, y ≫ QuadricFixedDiagonal.diagonal ℂ = x :=
  QuadricFixedDiagonal.fixed_iff_unique ℂ x

example : LinearMap.ker QuadricDiagonalBetti.diagonalPullback =
    LinearMap.ker QuadricSpecialization.specialize :=
  QuadricDiagonalBetti.pullback_kernel_specialize

example : LinearMap.ker QuadricDiagonalBetti.diagonalPullback =
    LinearMap.ker (QuadricSquareFiber.comparison 0) :=
  QuadricDiagonalBetti.pullback_kernel_collision

variable (ℓ : ℕ) [Fact ℓ.Prime]

-- Compare ordinary small-site sheaf cohomology in every degree, including
-- the coefficient transitions that determine the two integral towers.
open EtaleCohomology in
attribute [local instance] EtaleCohomology.smallGrothendieck in
example (Y : Scheme.{0}) {F G : SiteSheaf} (g : F ⟶ G) (i : ℕ) (x : H F i Y) :
    bigSmall Y G i (((cohomology i).map g).app (Opposite.op Y) x) =
      Sheaf.H.map ((restrictSmall Y).map g) i (bigSmall Y F i x) :=
  bigSmall_natural Y g i x

open EtaleTate in
attribute [local instance] EtaleCohomology.smallGrothendieck in
example (Y : Scheme.{0}) (i n : ℕ) (x : (tower ℓ i Y).obj (n + 1)) :
    stageEquiv ℓ i Y n ((tower ℓ i Y).step n x) =
      Sheaf.H.map (smallTransition ℓ n Y) i (stageEquiv ℓ i Y (n + 1) x) :=
  stageEquiv_step ℓ i Y n x

open EtaleTate in
example (Y : Scheme.{0}) (i n : ℕ) (x : integral ℓ i Y) :
    (integralEquiv ℓ i Y x).val n = stageEquiv ℓ i Y n (x.val n) :=
  integralEquiv_apply ℓ i Y x n

example (c : SmallLineCoordinates ℓ) (h : SmallQuadricBound ℓ) :
    LinearMap.ker (QuadricEtale.restrict ℓ) =
      Submodule.span ℚ_[ℓ] {aVanishingCycle ℓ (generator ℓ (lineCoordinatesOfSmall ℓ c))} ∧
    aVanishingCycle ℓ (generator ℓ (lineCoordinatesOfSmall ℓ c)) ≠ 0 :=
  (vanishing_line_of_small ℓ c h).2

-- Kummer exactness, affine descent, and the normalized signed class.
open EtaleTate in
example {X : Scheme.{0}} (p : X ⟶ Spec (.of ℂ)) (m : ℕ) (hm : 0 < m) :
    (kummerSequence X m).ShortExact :=
  kummerSequence_exact p m hm

open EtaleCohomology EtaleTate in
example (R : CommRingCat.{0}) [IsDomain R] [IsPrincipalIdealRing R] :
    Subsingleton (H bigUnits 1 (Spec R)) :=
  EtaleLine.affine_pid R

open EtaleLine in
example (n k : ℕ) : k • (integralHyperplane ℓ).val n = 0 ↔ ℓ ^ n ∣ k :=
  hyperplane_order ℓ n k

example (n : ℕ) : Function.Injective (kummerPair ℓ n) :=
  kummerPair_injective ℓ n

example : normalizedCycle ℓ ≠ 0 ∧ QuadricEtale.restrict ℓ (normalizedCycle ℓ) = 0 ∧
    QuadricEtale.swap ℓ (normalizedCycle ℓ) = -normalizedCycle ℓ ∧
    probe ℓ (normalizedCycle ℓ) = EtaleLine.rationalHyperplane ℓ ∧
    signedProjector ℓ (normalizedCycle ℓ) = normalizedCycle ℓ :=
  ⟨normalizedCycle_ne_zero ℓ, normalizedCycle_properties ℓ⟩

example (h : SmallQuadricBound ℓ) :
    LinearMap.ker (QuadricEtale.restrict ℓ) =
      Submodule.span ℚ_[ℓ] {normalizedCycle ℓ} :=
  (normalized_vanishing_line ℓ h).2.1

open QuadricBettiEtale in
example : Function.Injective (extended ℓ (EtaleLine.rationalHyperplane ℓ)) :=
  normalized_injective ℓ

open QuadricBettiEtale in
example (h : PrimeQuadricBound ℓ) :
    Function.Bijective (extended ℓ (EtaleLine.rationalHyperplane ℓ)) :=
  normalized_bijective ℓ h

open EtaleTate in
example {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) (i b n : ℕ)
    (h : Finite (smallH ℓ i Y 1) ∧ Nat.card (smallH ℓ i Y 1) ≤ b) :
    Finite (smallH ℓ i Y n) ∧ Nat.card (smallH ℓ i Y n) ≤ b ^ n :=
  smallH_bound p ℓ i b h n

example : PrimeQuadricBound ℓ ↔ Function.Surjective (kummerPair ℓ 1) :=
  primeBound_iff_kummerPair_surjective ℓ

example (h : PrimeQuadricBound ℓ) :
    LinearMap.range (QuadricEtale.swap ℓ - 1) = LinearMap.ker (QuadricEtale.restrict ℓ) ∧
    LinearMap.ker (QuadricEtale.restrict ℓ) = Submodule.span ℚ_[ℓ] {normalizedCycle ℓ} ∧
    normalizedCycle ℓ ≠ 0 :=
  normalized_vanishing_line_of_prime ℓ h

section

open EtaleRuling EtaleCohomology EtaleTate

example : Nat.card {x : E ℓ 2 quadric // ChartZero ℓ x} = ℓ ^ 2 :=
  chartZero_card ℓ

example (x : E ℓ 2 quadric) : ChartZero ℓ x ↔ ∃ ab, chartPair ℓ ab = x :=
  chartZero_iff ℓ x

example : Nat.card {x : DiagonalKernel ℓ // ChartZero ℓ x.val} = ℓ :=
  signedChart_card ℓ

example : PrimeQuadricBound ℓ ↔ Nat.card (DiagonalKernel ℓ) = ℓ :=
  primeBound_iff_diagonal_card ℓ

example (x : E ℓ 2 quadric) : Collision ℓ x ↔ planeObstruction ℓ (residual ℓ x) = 0 :=
  collision_iff_obstruction ℓ x

example : Function.Surjective (kummerPair ℓ 1) ↔
    ∀ x : E ℓ 2 quadric, res ℓ 2 Δ x = 0 →
      res ℓ 2 (Limits.pullback.fst π₀ π₀) (res ℓ 2 j₀ x) =
        res ℓ 2 (Limits.pullback.snd π₀ π₀) (res ℓ 2 j₀ x) :=
  kummerPair_surjective_iff_residualCollision ℓ

example : PrimeQuadricBound ℓ ↔
    ∀ x : E ℓ 2 quadric, res ℓ 2 Δ x = 0 → planeObstruction ℓ x = 0 :=
  primeBound_iff_planeObstruction ℓ

example : (EtaleLine.integralHyperplane ℓ).val 1 ∈ lineKernel ℓ :=
  EtaleLine.hyperplane_mem_lineKernel ℓ

-- Compare the two connecting maps on the actual unit, including its sign.
open EtaleLine in
example (n : ℕ) : (integralHyperplane ℓ).val n =
    EtalePair.boundary (mu ℓ n) EtaleLine.square (projectiveLineOverlap_isPullback ℂ)
      charts_cover 1 (kummerUnits pG ℓ n coordinate) :=
  integralHyperplane_clutch ℓ n

open EtaleLine in
example (n : ℕ) : (integralHyperplane ℓ).val n =
    -clutchAt ℓ n (kummerUnits pG ℓ n coordinate) ↔ ℓ ^ n ∣ 2 :=
  integralHyperplane_neg_clutch_iff ℓ n

example : (signedChart ℓ (lineClass ℓ ⟨1, (Fact.out : ℓ.Prime).one_lt⟩)).val =
    kummerPair ℓ 1 (-1, 1) := by
  rw [signedChart_lineClass_val]
  exact congrArg (kummerPair ℓ 1)
    (Prod.ext (congrArg (fun x : ZMod (ℓ ^ 1) ↦ -x) Nat.cast_one) Nat.cast_one)

open EtaleLine in
example (n : ℕ) : (integralCycle ℓ).val n =
    stage ℓ 2 (projectiveLineProductSnd ℂ) n (clutchAt ℓ n (kummerUnits pG ℓ n coordinate)) -
    stage ℓ 2 (projectiveLineProductFst ℂ) n (clutchAt ℓ n (kummerUnits pG ℓ n coordinate)) :=
  integralCycle_clutch ℓ n

example : Set.range (signedKummer ℓ) = Set.range (signedChart ℓ) :=
  range_signedKummer ℓ

example : PrimeQuadricBound ℓ ↔ ∀ z : H bigUnits 2 quadric, ℓ • z = 0 → z = 0 :=
  primeBound_iff_torsion_free ℓ

example (n : ℕ) (x : (tower ℓ 2 quadric).obj n) :
    ChartZeroAt ℓ n x ↔ ∃! a, kummerPair ℓ n a = x :=
  chartZeroAt_iff_unique ℓ n x

example (n : ℕ) (x : (tower ℓ 2 quadric).obj n) (hx : stage ℓ 2 Δ n x = 0) :
    ChartZeroAt ℓ n x ↔ ∃! k, kummerPair ℓ n (-k, k) = x :=
  signedKummerAt_iff ℓ n x hx

example (x : integral ℓ 2 quadric) :
    (integralPull ℓ 2 Δ x = 0 ∧ ∀ i j, integralPull ℓ 2 (corner i j) x = 0) ↔
      ∃! r : ℤ_[ℓ], r • integralCycle ℓ = x :=
  integral_signed_iff ℓ x

example (x : QuadricEtale.Surface ℓ) :
    (QuadricEtale.restrict ℓ x = 0 ∧ ∀ i j, pull ℓ 2 (corner i j) x = 0) ↔
      x ∈ Submodule.span ℚ_[ℓ] {normalizedCycle ℓ} :=
  rational_signed_iff ℓ x

example : LinearMap.ker (QuadricEtale.restrict ℓ) = Submodule.span ℚ_[ℓ] {normalizedCycle ℓ} ↔
    ∀ x : QuadricEtale.Surface ℓ, QuadricEtale.restrict ℓ x = 0 → pull ℓ 2 j₀ x = 0 :=
  kernel_iff_rationalCorner ℓ

example (h : ResidualCollision ℓ) :
    LinearMap.range (QuadricEtale.swap ℓ - 1) = LinearMap.ker (QuadricEtale.restrict ℓ) ∧
    LinearMap.ker (QuadricEtale.restrict ℓ) = Submodule.span ℚ_[ℓ] {normalizedCycle ℓ} ∧
    normalizedCycle ℓ ≠ 0 :=
  normalized_vanishing_line_of_collision ℓ h

end

example (a : QuadricEtale.Line ℓ) :
    QuadricEtale.restrict ℓ (aVanishingCycle ℓ a) = 0 ∧
    probe ℓ (aVanishingCycle ℓ a) = a :=
  ⟨restrict_aVanishingCycle ℓ a, probe_signed ℓ a⟩

example (a : QuadricEtale.Line ℓ) (ha : a ≠ 0) :
    QuadricBettiEtale.comparison ℓ a QuadricReflection.delta ≠ 0 := by
  rw [QuadricBettiEtale.comparison_delta]
  exact signed_ne_zero ℓ ha

example : LinearMap.ker (QuadricEtale.restrict ℓ) ⊓ QuadricEtale.rulings ℓ =
    LinearMap.range (aVanishingCycle ℓ) := ruling_kernel ℓ

example (c : LineCoordinates ℓ) (h : QuadricBound ℓ) :
    LinearMap.range (QuadricEtale.swap ℓ - 1) = LinearMap.ker (QuadricEtale.restrict ℓ) ∧
    LinearMap.ker (QuadricEtale.restrict ℓ) =
      Submodule.span ℚ_[ℓ] {aVanishingCycle ℓ (generator ℓ c)} ∧
    aVanishingCycle ℓ (generator ℓ c) ≠ 0 := vanishing_line ℓ c h

-- The projector exists independently of the finite-level computations.
example : IsIdempotentElem (signedProjector ℓ) ∧
    Commute (signedProjector ℓ) (QuadricEtale.swap ℓ) :=
  ⟨signedProjector_idempotent ℓ, signedProjector_commute ℓ⟩

example (a : QuadricEtale.Line ℓ) (ha : a ≠ 0) :
    Function.Injective (QuadricBettiEtale.extended ℓ a) :=
  QuadricBettiEtale.extended_injective ℓ a ha

open scoped TensorProduct in
example (c : LineCoordinates ℓ) (h : QuadricBound ℓ) :
    QuadricBettiEtale.rulingEquiv ℓ c h (1 ⊗ₜ[ℚ] QuadricReflection.delta) =
      aVanishingCycle ℓ (generator ℓ c) :=
  QuadricBettiEtale.rulingEquiv_delta ℓ c h

end

open Lean Elab Command in
run_cmd do
  let env ← Lean.getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  for declaration in [
      `HodgeConjecture.InvolutionSplitting.average,
      `HodgeConjecture.InvolutionSplitting.sign,
      `HodgeConjecture.InvolutionSplitting.average_apply,
      `HodgeConjecture.InvolutionSplitting.sign_apply,
      `HodgeConjecture.InvolutionSplitting.sum,
      `HodgeConjecture.InvolutionSplitting.projections,
      `HodgeConjecture.InvolutionSplitting.sign_fixed_iff,
      `HodgeConjecture.InvolutionSplitting.sign_range,
      `HodgeConjecture.InvolutionSplitting.sign_range_sub,
      `HodgeConjecture.InvolutionSplitting.sign_natural,
      `HodgeConjecture.InvolutionSplitting.comparison_iff,
      `HodgeConjecture.QuadricRulings.Space,
      `HodgeConjecture.QuadricRulings.quadric,
      `HodgeConjecture.QuadricRulings.P,
      `HodgeConjecture.QuadricRulings.P_ne_zero,
      `HodgeConjecture.QuadricRulings.line,
      `HodgeConjecture.QuadricRulings.mem_line,
      `HodgeConjecture.QuadricRulings.P_mem_line,
      `HodgeConjecture.QuadricRulings.lineEquiv,
      `HodgeConjecture.QuadricRulings.line_finrank,
      `HodgeConjecture.QuadricRulings.line_subset_quadric,
      `HodgeConjecture.QuadricRulings.line_injective,
      `HodgeConjecture.QuadricRulings.line_eq_neg_iff,
      `HodgeConjecture.QuadricRulings.line_inf_neg,
      `HodgeConjecture.QuadricRulings.tangent,
      `HodgeConjecture.QuadricRulings.tangent_section,
      `HodgeConjecture.QuadricRulings.lines_through_P,
      `HodgeConjecture.QuadricRulings.matrix,
      `HodgeConjecture.QuadricRulings.matrixEquiv,
      `HodgeConjecture.QuadricRulings.mem_quadric_iff_det,
      `HodgeConjecture.QuadricRulings.mem_quadric_iff_segre,
      `HodgeConjecture.QuadricRulings.line_iff_right_factor,
      `HodgeConjecture.QuadricRulings.line_neg_iff_left_factor,
      `HodgeConjecture.QuadricRulings.segre_exchange,
      `HodgeConjecture.QuadricRulings.lift,
      `HodgeConjecture.QuadricRulings.loop,
      `HodgeConjecture.QuadricRulings.continuous_lift,
      `HodgeConjecture.QuadricRulings.continuous_loop,
      `HodgeConjecture.QuadricRulings.lift_sq,
      `HodgeConjecture.QuadricRulings.lift_ne_zero,
      `HodgeConjecture.QuadricRulings.loop_ne_zero,
      `HodgeConjecture.QuadricRulings.lift_zero,
      `HodgeConjecture.QuadricRulings.lift_one,
      `HodgeConjecture.QuadricRulings.loop_zero,
      `HodgeConjecture.QuadricRulings.loop_one,
      `HodgeConjecture.QuadricRulings.lift_endpoint,
      `HodgeConjecture.QuadricRulings.line_monodromy,
      `HodgeConjecture.QuadricRulings.lift_add_one,
      `HodgeConjecture.QuadricRulings.line_exchange,
      `HodgeConjecture.QuadricVanishingSphere.Triple,
      `HodgeConjecture.QuadricVanishingSphere.sphere,
      `HodgeConjecture.QuadricVanishingSphere.direction,
      `HodgeConjecture.QuadricVanishingSphere.direction_finite,
      `HodgeConjecture.QuadricVanishingSphere.direction_infinity,
      `HodgeConjecture.QuadricVanishingSphere.direction_reciprocal,
      `HodgeConjecture.QuadricVanishingSphere.continuous_direction,
      `HodgeConjecture.QuadricVanishingSphere.direction_mem,
      `HodgeConjecture.QuadricVanishingSphere.stereographic,
      `HodgeConjecture.QuadricVanishingSphere.stereographic_direction,
      `HodgeConjecture.QuadricVanishingSphere.direction_stereographic,
      `HodgeConjecture.QuadricVanishingSphere.vanishing,
      `HodgeConjecture.QuadricVanishingSphere.continuous_vanishing,
      `HodgeConjecture.QuadricVanishingSphere.vanishing_zero,
      `HodgeConjecture.QuadricVanishingSphere.vanishing_mem,
      `HodgeConjecture.QuadricVanishingSphere.vanishing_injective,
      `HodgeConjecture.QuadricVanishingSphere.range_vanishing,
      `HodgeConjecture.QuadricVanishingSphere.sphereHomeomorph,
      `HodgeConjecture.QuadricVanishingSphere.sphereHomeomorph_apply,
      `HodgeConjecture.QuadricVanishingSphere.patch,
      `HodgeConjecture.QuadricVanishingSphere.patch_zero,
      `HodgeConjecture.QuadricVanishingSphere.continuous_patch,
      `HodgeConjecture.QuadricVanishingSphere.vanishing_quadric,
      `HodgeConjecture.QuadricVanishingSphere.representative,
      `HodgeConjecture.QuadricVanishingSphere.representative_finite,
      `HodgeConjecture.QuadricVanishingSphere.representative_infinity,
      `HodgeConjecture.QuadricVanishingSphere.representative_conj,
      `HodgeConjecture.QuadricVanishingSphere.representative_has_one,
      `HodgeConjecture.QuadricVanishingSphere.representative_ne_zero,
      `HodgeConjecture.QuadricVanishingSphere.exists_smul_representative,
      `HodgeConjecture.QuadricVanishingSphere.representative_unique,
      `HodgeConjecture.QuadricVanishingSphere.segre,
      `HodgeConjecture.QuadricVanishingSphere.segre_ne_zero,
      `HodgeConjecture.QuadricVanishingSphere.exists_smul_segre,
      `HodgeConjecture.QuadricVanishingSphere.segre_unique,
      `HodgeConjecture.QuadricVanishingSphere.smul_segre_unique,
      `HodgeConjecture.QuadricVanishingSphere.trace_segre_finite,
      `HodgeConjecture.QuadricVanishingSphere.trace_segre_infinity,
      `HodgeConjecture.QuadricVanishingSphere.trace_segre_ne,
      `HodgeConjecture.QuadricVanishingSphere.projection,
      `HodgeConjecture.QuadricVanishingSphere.trace_projection,
      `HodgeConjecture.QuadricVanishingSphere.projection_idempotent,
      `HodgeConjecture.QuadricVanishingSphere.projection_rank,
      `HodgeConjecture.QuadricVanishingSphere.projection_hermitian,
      `HodgeConjecture.QuadricVanishingSphere.pencilMatrix,
      `HodgeConjecture.QuadricVanishingSphere.pencilMatrix_vanishing,
      `HodgeConjecture.QuadricVanishingSphere.continuous_projection,
      `HodgeConjecture.QuadricProjectiveSpace.Target,
      `HodgeConjecture.QuadricProjectiveSpace.pairing,
      `HodgeConjecture.QuadricProjectiveSpace.proj,
      `HodgeConjecture.QuadricProjectiveSpace.continuousAt_proj,
      `HodgeConjecture.QuadricProjectiveSpace.proj_eq_iff,
      `HodgeConjecture.QuadricContraction.Mat,
      `HodgeConjecture.QuadricContraction.traceless,
      `HodgeConjecture.QuadricContraction.contract,
      `HodgeConjecture.QuadricContraction.cone,
      `HodgeConjecture.QuadricContraction.traceless_smul,
      `HodgeConjecture.QuadricContraction.contract_smul,
      `HodgeConjecture.QuadricContraction.continuous_contract,
      `HodgeConjecture.QuadricContraction.trace_traceless,
      `HodgeConjecture.QuadricContraction.matrix_contract,
      `HodgeConjecture.QuadricContraction.expand,
      `HodgeConjecture.QuadricContraction.matrix_zero_smul,
      `HodgeConjecture.QuadricContraction.expand_smul,
      `HodgeConjecture.QuadricContraction.expand_zero,
      `HodgeConjecture.QuadricContraction.expand_contract,
      `HodgeConjecture.QuadricContraction.trace_expand,
      `HodgeConjecture.QuadricContraction.contract_expand,
      `HodgeConjecture.QuadricContraction.cone_ne_zero,
      `HodgeConjecture.QuadricContraction.cone_mem,
      `HodgeConjecture.QuadricContraction.matrix_cone_zero_iff,
      `HodgeConjecture.QuadricContraction.vertex,
      `HodgeConjecture.QuadricContraction.contract_projection,
      `HodgeConjecture.QuadricContraction.cone_graph,
      `HodgeConjecture.QuadricContraction.cone_eq_iff,
      `HodgeConjecture.QuadricContraction.cone_surjective,
      `HodgeConjecture.QuadricFamily.rescale,
      `HodgeConjecture.QuadricFamily.rescale_zero,
      `HodgeConjecture.QuadricFamily.rescale_one,
      `HodgeConjecture.QuadricFamily.trace_rescale,
      `HodgeConjecture.QuadricFamily.rescale_mul,
      `HodgeConjecture.QuadricFamily.rescale_smul,
      `HodgeConjecture.QuadricFamily.deform,
      `HodgeConjecture.QuadricFamily.deform_zero,
      `HodgeConjecture.QuadricFamily.deform_smul,
      `HodgeConjecture.QuadricFamily.continuous_deform,
      `HodgeConjecture.QuadricFamily.matrix_deform,
      `HodgeConjecture.QuadricFamily.matrix_deform_one,
      `HodgeConjecture.QuadricFamily.deform_mem,
      `HodgeConjecture.QuadricFamily.deform_ne_zero,
      `HodgeConjecture.QuadricFamily.deform_projection,
      `HodgeConjecture.QuadricFamily.deform_graph,
      `HodgeConjecture.QuadricFamily.rescale_segre,
      `HodgeConjecture.QuadricFamily.deform_eq_iff,
      `HodgeConjecture.QuadricFamily.deform_surjective,
      `HodgeConjecture.SegreContinuous.M,
      `HodgeConjecture.SegreContinuous.descend,
      `HodgeConjecture.SingularHomologyEvaluation.chains,
      `HodgeConjecture.SingularHomologyEvaluation.Homology,
      `HodgeConjecture.SingularHomologyEvaluation.push,
      `HodgeConjecture.SingularHomologyEvaluation.evaluation,
      `HodgeConjecture.SingularHomologyEvaluation.natural,
      `HodgeConjecture.SingularHomologyEvaluation.ext,
      `HodgeConjecture.SingularHomologyEvaluation.represent,
      `HodgeConjecture.SingularHomologyEvaluation.evaluation_represent,
      `HodgeConjecture.PinchDescent.openEmbedding_bijective,
      `HodgeConjecture.PinchDescent.supported_bijective,
      `HodgeConjecture.PinchDescent.pinchSetoid,
      `HodgeConjecture.PinchDescent.Pinch,
      `HodgeConjecture.PinchDescent.pinch,
      `HodgeConjecture.PinchDescent.pinch_eq_iff,
      `HodgeConjecture.PinchDescent.pinch_isQuotientMap,
      `HodgeConjecture.PinchDescent.pinch_preimage_image,
      `HodgeConjecture.PinchDescent.pinch_openEmbedding,
      `HodgeConjecture.PinchDescent.pinch_supported_bijective,
      `HodgeConjecture.PinchDescent.descends,
      `HodgeConjecture.ProjectiveLineProductGraph.swapScheme,
      `HodgeConjecture.ProjectiveLineProductGraph.swapScheme_fst,
      `HodgeConjecture.ProjectiveLineProductGraph.swapScheme_snd,
      `HodgeConjecture.ProjectiveLineProductGraph.swapScheme_over,
      `HodgeConjecture.ProjectiveLineProductGraph.swapScheme_comp,
      `HodgeConjecture.ProjectiveLineProductGraph.swapMap,
      `HodgeConjecture.ProjectiveLineProductGraph.swapMap_comp,
      `HodgeConjecture.ProjectiveLineProductGraph.swapMap_fst,
      `HodgeConjecture.ProjectiveLineProductGraph.swapMap_snd,
      `HodgeConjecture.ProjectiveLineProductGraph.swapMap_firstMap,
      `HodgeConjecture.ProjectiveLineProductGraph.swapMap_secondMap,
      `HodgeConjecture.ProjectiveLineProductGraph.swap,
      `HodgeConjecture.ProjectiveLineProductGraph.swap_first,
      `HodgeConjecture.ProjectiveLineProductGraph.swap_second,
      `HodgeConjecture.ProjectiveLineProductGraph.swap_involutive,
      `HodgeConjecture.ProjectiveLineProductGraph.swapMap_preimage_first,
      `HodgeConjecture.ProjectiveLineProductGraph.swapMap_preimage_second,
      `HodgeConjecture.ProjectiveLineProductGraph.swapMap_preimage_F,
      `HodgeConjecture.ProjectiveLineProductGraph.swapSupported,
      `HodgeConjecture.ProjectiveLineProductGraph.forget_swapSupported,
      `HodgeConjecture.ProjectiveLineProductGraph.swapSupported_firstLift,
      `HodgeConjecture.ProjectiveLineProductGraph.swapSupported_secondLift,
      `HodgeConjecture.ProjectiveLineProductGraph.swapSupported_involutive,
      `HodgeConjecture.QuadricReflection.delta,
      `HodgeConjecture.QuadricReflection.delta_eq,
      `HodgeConjecture.QuadricReflection.delta_pairing,
      `HodgeConjecture.QuadricReflection.delta_ne_zero,
      `HodgeConjecture.QuadricReflection.signed_pairing,
      `HodgeConjecture.QuadricReflection.reflection,
      `HodgeConjecture.QuadricReflection.sign_formula,
      `HodgeConjecture.QuadricReflection.sign_supported,
      `HodgeConjecture.QuadricReflection.sign_forget,
      `HodgeConjecture.QuadricReflection.swap_delta,
      `HodgeConjecture.QuadricReflection.sign_delta,
      `HodgeConjecture.QuadricReflection.average_zero_iff,
      `HodgeConjecture.QuadricReflection.sign_zero_iff,
      `HodgeConjecture.QuadricReflection.sign_range_delta,
      `HodgeConjecture.QuadricReflection.diagonal_kernel,
      `HodgeConjecture.QuadricReflection.factors_iff,
      `HodgeConjecture.QuadricReflection.kernel_criterion,
      `HodgeConjecture.QuadricReflection.swapChow,
      `HodgeConjecture.QuadricReflection.swapChow_section,
      `HodgeConjecture.QuadricReflection.chow_square,
      `HodgeConjecture.QuadricReflection.swapChow_involutive,
      `HodgeConjecture.QuadricReflection.chow_sign,
      `HodgeConjecture.QuadricReflection.mixed_zero,
      `HodgeConjecture.QuadricMonodromy.J,
      `HodgeConjecture.QuadricMonodromy.J_zero,
      `HodgeConjecture.QuadricMonodromy.J_infinity,
      `HodgeConjecture.QuadricMonodromy.J_finite,
      `HodgeConjecture.QuadricMonodromy.J_involutive,
      `HodgeConjecture.QuadricMonodromy.cohomologyPullback_J,
      `HodgeConjecture.QuadricMonodromy.coordinates,
      `HodgeConjecture.QuadricMonodromy.coordinates_apply,
      `HodgeConjecture.QuadricMonodromy.monodromyMap,
      `HodgeConjecture.QuadricMonodromy.coordinates_monodromy,
      `HodgeConjecture.QuadricMonodromy.first_monodromy,
      `HodgeConjecture.QuadricMonodromy.second_monodromy,
      `HodgeConjecture.QuadricMonodromy.monodromyMap_involutive,
      `HodgeConjecture.QuadricMonodromy.monodromyMap_first,
      `HodgeConjecture.QuadricMonodromy.monodromyMap_second,
      `HodgeConjecture.QuadricMonodromy.monodromy,
      `HodgeConjecture.QuadricMonodromy.monodromy_first,
      `HodgeConjecture.QuadricMonodromy.monodromy_second,
      `HodgeConjecture.QuadricMonodromy.monodromy_eq_swap,
      `HodgeConjecture.QuadricMonodromy.representative_J,
      `HodgeConjecture.QuadricMonodromy.matrix_exchange,
      `HodgeConjecture.QuadricMonodromy.matrix_exchange_unique,
      `HodgeConjecture.QuadricMonodromy.Represents,
      `HodgeConjecture.QuadricMonodromy.Represents.nonzero_quadric,
      `HodgeConjecture.QuadricMonodromy.exists_vector,
      `HodgeConjecture.QuadricMonodromy.existsUnique_represents,
      `HodgeConjecture.QuadricMonodromy.represents_neg_iff,
      `HodgeConjecture.QuadricMonodromy.endpoint_iff,
      `HodgeConjecture.QuadricGraphNeighborhood.A,
      `HodgeConjecture.QuadricGraphNeighborhood.coordinates,
      `HodgeConjecture.QuadricGraphNeighborhood.coordinates_graph,
      `HodgeConjecture.QuadricGraphNeighborhood.closed_A,
      `HodgeConjecture.QuadricGraphNeighborhood.lengthSq,
      `HodgeConjecture.QuadricGraphNeighborhood.continuous_lengthSq,
      `HodgeConjecture.QuadricGraphNeighborhood.lengthSq_direction,
      `HodgeConjecture.QuadricGraphNeighborhood.segment,
      `HodgeConjecture.QuadricGraphNeighborhood.continuous_segment,
      `HodgeConjecture.QuadricGraphNeighborhood.U,
      `HodgeConjecture.QuadricGraphNeighborhood.open_U,
      `HodgeConjecture.QuadricGraphNeighborhood.A_subset_U,
      `HodgeConjecture.QuadricGraphNeighborhood.chord,
      `HodgeConjecture.QuadricGraphNeighborhood.continuous_chord,
      `HodgeConjecture.QuadricGraphNeighborhood.lengthSq_chord_pos,
      `HodgeConjecture.QuadricGraphNeighborhood.path,
      `HodgeConjecture.QuadricGraphNeighborhood.continuous_path,
      `HodgeConjecture.QuadricGraphNeighborhood.path_zero,
      `HodgeConjecture.QuadricGraphNeighborhood.path_one,
      `HodgeConjecture.QuadricGraphNeighborhood.first,
      `HodgeConjecture.QuadricGraphNeighborhood.graphHomotopy,
      `HodgeConjecture.QuadricGraphNeighborhood.restriction_zero,
      `HodgeConjecture.QuadricGraphNeighborhood.exists_neighborhood,
      `HodgeConjecture.QuadricSquareFiber.comparison,
      `HodgeConjecture.QuadricSquareFiber.comparison_apply,
      `HodgeConjecture.QuadricSquareFiber.comparison_first,
      `HodgeConjecture.QuadricSquareFiber.comparison_second,
      `HodgeConjecture.QuadricSquareFiber.comparison_swap,
      `HodgeConjecture.QuadricSquareFiber.forget_comparison,
      `HodgeConjecture.QuadricSquareFiber.rootWeights,
      `HodgeConjecture.QuadricSquareFiber.rootWeights_injective,
      `HodgeConjecture.QuadricSquareFiber.rootWeights_comparison,
      `HodgeConjecture.QuadricSquareFiber.comparisonEquiv,
      `HodgeConjecture.QuadricSquareFiber.comparisonEquiv_apply,
      `HodgeConjecture.QuadricSquareFiber.comparison_total,
      `HodgeConjecture.QuadricSquareFiber.comparison_zero_apply,
      `HodgeConjecture.QuadricSquareFiber.comparison_zero_iff,
      `HodgeConjecture.QuadricSquareFiber.comparison_zero_signed,
      `HodgeConjecture.QuadricSquareFiber.comparison_zero_total,
      `HodgeConjecture.QuadricCollision.Pairs,
      `HodgeConjecture.QuadricCollision.off,
      `HodgeConjecture.QuadricCollision.off_entries,
      `HodgeConjecture.QuadricCollision.off_square,
      `HodgeConjecture.QuadricCollision.off_ne_one,
      `HodgeConjecture.QuadricCollision.anti,
      `HodgeConjecture.QuadricCollision.anti_idempotent,
      `HodgeConjecture.QuadricCollision.select,
      `HodgeConjecture.QuadricCollision.select_entries,
      `HodgeConjecture.QuadricCollision.select_idempotent,
      `HodgeConjecture.QuadricCollision.select_off,
      `HodgeConjecture.QuadricCollision.off_intersection,
      `HodgeConjecture.QuadricCollision.off_action,
      `HodgeConjecture.QuadricCollision.sheetClasses,
      `HodgeConjecture.QuadricCollision.sheetClasses_apply,
      `HodgeConjecture.QuadricCollision.sheetClasses_bijective,
      `HodgeConjecture.QuadricCollision.off_square_commutes,
      `HodgeConjecture.QuadricCollision.convolution_comparison,
      `HodgeConjecture.QuadricCollision.pairTests,
      `HodgeConjecture.QuadricCollision.pairTests_entries,
      `HodgeConjecture.QuadricCollision.pairTests_injective,
      `HodgeConjecture.QuadricCollision.selector_comparison,
      `HodgeConjecture.QuadricCollision.residual_comparison,
      `HodgeConjecture.QuadricCone.Fiber,
      `HodgeConjecture.QuadricCone.continuous_proj_cone,
      `HodgeConjecture.QuadricCone.coneMap,
      `HodgeConjecture.QuadricCone.coneMap_val,
      `HodgeConjecture.QuadricCone.coneMap_surjective,
      `HodgeConjecture.QuadricCone.mem_A_iff,
      `HodgeConjecture.QuadricCone.coneMap_fibers,
      `HodgeConjecture.QuadricCone.coneHomeomorph,
      `HodgeConjecture.QuadricCone.coneHomeomorph_pinch,
      `HodgeConjecture.QuadricTransport.Root,
      `HodgeConjecture.QuadricTransport.vector,
      `HodgeConjecture.QuadricTransport.vector_represents,
      `HodgeConjecture.QuadricTransport.vector_ne_zero,
      `HodgeConjecture.QuadricTransport.represents_iff,
      `HodgeConjecture.QuadricTransport.continuous_proj_vector,
      `HodgeConjecture.QuadricTransport.chartMap,
      `HodgeConjecture.QuadricTransport.chartMap_bijective,
      `HodgeConjecture.QuadricTransport.continuous_chartMap,
      `HodgeConjecture.QuadricTransport.chart,
      `HodgeConjecture.QuadricTransport.chart_val,
      `HodgeConjecture.QuadricTransport.continuous_chart,
      `HodgeConjecture.QuadricTransport.chart_neg,
      `HodgeConjecture.QuadricTransport.root_ne_zero,
      `HodgeConjecture.QuadricTransport.chart_endpoint,
      `HodgeConjecture.QuadricTransport.loopChart,
      `HodgeConjecture.QuadricTransport.loopChart_val,
      `HodgeConjecture.QuadricTransport.continuous_loopChart,
      `HodgeConjecture.QuadricTransport.loopChart_endpoint,
      `HodgeConjecture.QuadricLines.mem_line_iff,
      `HodgeConjecture.QuadricLines.J_one,
      `HodgeConjecture.QuadricLines.mem_line_neg_iff,
      `HodgeConjecture.QuadricLines.constMap,
      `HodgeConjecture.QuadricLines.horizontalMap,
      `HodgeConjecture.QuadricLines.verticalMap,
      `HodgeConjecture.QuadricLines.coordinates_horizontalMap,
      `HodgeConjecture.QuadricLines.coordinates_verticalMap,
      `HodgeConjecture.QuadricLines.mem_range_horizontalMap,
      `HodgeConjecture.QuadricLines.mem_range_verticalMap,
      `HodgeConjecture.QuadricLines.mem_line_iff_range,
      `HodgeConjecture.QuadricLines.mem_line_neg_iff_range,
      `HodgeConjecture.QuadricLines.horizontalMap_mem,
      `HodgeConjecture.QuadricLines.verticalMap_mem,
      `HodgeConjecture.QuadricLines.degree_const,
      `HodgeConjecture.QuadricLines.graphCycle_const,
      `HodgeConjecture.QuadricLines.push_horizontalMap,
      `HodgeConjecture.QuadricLines.push_monodromy_horizontal,
      `HodgeConjecture.QuadricLines.push_verticalMap,
      `HodgeConjecture.QuadricDescent.patch_represents,
      `HodgeConjecture.QuadricDescent.pinch_restrict,
      `HodgeConjecture.QuadricDescent.pinch_image,
      `HodgeConjecture.QuadricDescent.pinch_invariant,
      `HodgeConjecture.QuadricDescent.image_of_pinch,
      `HodgeConjecture.QuadricDescent.push_zero_iff,
      `HodgeConjecture.QuadricSmoothing.continuous_proj_deform,
      `HodgeConjecture.QuadricSmoothing.family,
      `HodgeConjecture.QuadricSmoothing.family_val,
      `HodgeConjecture.QuadricSmoothing.continuous_family,
      `HodgeConjecture.QuadricSmoothing.family_surjective,
      `HodgeConjecture.QuadricSmoothing.family_injective,
      `HodgeConjecture.QuadricSmoothing.smoothHomeomorph,
      `HodgeConjecture.QuadricSmoothing.smoothHomeomorph_apply,
      `HodgeConjecture.QuadricSmoothing.family_zero,
      `HodgeConjecture.QuadricSmoothing.family_zero_fibers,
      `HodgeConjecture.QuadricSmoothing.family_one_iff,
      `HodgeConjecture.QuadricSmoothing.family_graph,
      `HodgeConjecture.QuadricRulingHomology.lineCycle,
      `HodgeConjecture.QuadricRulingHomology.evaluation_lineCycle,
      `HodgeConjecture.QuadricRulingHomology.graphCycle,
      `HodgeConjecture.QuadricRulingHomology.evaluation_graphCycle,
      `HodgeConjecture.QuadricRulingHomology.vanishingCycle,
      `HodgeConjecture.QuadricRulingHomology.evaluation_vanishingCycle,
      `HodgeConjecture.QuadricRulingHomology.evaluation_delta_vanishingCycle,
      `HodgeConjecture.QuadricRulingHomology.vanishingCycle_ne_zero,
      `HodgeConjecture.QuadricRulingHomology.canonicalLineCycle,
      `HodgeConjecture.QuadricRulingHomology.evaluation_canonicalLineCycle,
      `HodgeConjecture.QuadricRulingHomology.vertical,
      `HodgeConjecture.QuadricRulingHomology.horizontal,
      `HodgeConjecture.QuadricRulingHomology.evaluation_vertical,
      `HodgeConjecture.QuadricRulingHomology.evaluation_horizontal,
      `HodgeConjecture.QuadricRulingHomology.homology_ext,
      `HodgeConjecture.QuadricRulingHomology.rulings,
      `HodgeConjecture.QuadricRulingHomology.rulings_apply,
      `HodgeConjecture.QuadricRulingHomology.rulings_symm_apply,
      `HodgeConjecture.QuadricRulingHomology.rulings_first,
      `HodgeConjecture.QuadricRulingHomology.rulings_second,
      `HodgeConjecture.QuadricRulingHomology.evaluation_rulings,
      `HodgeConjecture.QuadricRulingHomology.vanishingCycle_eq,
      `HodgeConjecture.QuadricRulingHomology.rulings_delta,
      `HodgeConjecture.QuadricRulingHomology.rulings_symm_vanishingCycle,
      `HodgeConjecture.QuadricRulingHomology.rulings_swap,
      `HodgeConjecture.QuadricSpecialization.SmoothH2,
      `HodgeConjecture.QuadricSpecialization.ConeH2,
      `HodgeConjecture.QuadricSpecialization.sp,
      `HodgeConjecture.QuadricSpecialization.cone_image,
      `HodgeConjecture.QuadricSpecialization.cone_invariant,
      `HodgeConjecture.QuadricSpecialization.sp_zero_iff,
      `HodgeConjecture.QuadricSpecialization.sp_vanishingCycle,
      `HodgeConjecture.QuadricSpecialization.sp_horizontal,
      `HodgeConjecture.QuadricSpecialization.sp_vertical_ne_zero,
      `HodgeConjecture.QuadricSpecialization.specialize,
      `HodgeConjecture.QuadricSpecialization.specialize_formula,
      `HodgeConjecture.QuadricSpecialization.specialize_zero_iff,
      `HodgeConjecture.QuadricSpecialization.specialize_kernel,
      `HodgeConjecture.QuadricSpecialization.sp_kernel,
      `HodgeConjecture.QuadricSpecialization.T,
      `HodgeConjecture.QuadricSpecialization.homology_reflection,
      `HodgeConjecture.QuadricSpecialization.T_rulings,
      `HodgeConjecture.QuadricSpecialization.T_involutive,
      `HodgeConjecture.QuadricSpecialization.T_vanishingCycle,
      `HodgeConjecture.QuadricSpecialization.sp_T,
      `HodgeConjecture.QuadricSpecialization.sp_sign,
      `HodgeConjecture.QuadricSpecialization.sp_variation,
      `HodgeConjecture.QuadricSpecialization.square_comparison,
      `HodgeConjecture.QuadricSpecialization.selector_kernel,
      `HodgeConjecture.QuadricSpecialization.chow_vanishes,
      `HodgeConjecture.QuadricComparison.diagonalProjector,
      `HodgeConjecture.QuadricComparison.diagonalProjector_idempotent,
      `HodgeConjecture.QuadricComparison.tests,
      `HodgeConjecture.QuadricComparison.tests_injective,
      `HodgeConjecture.QuadricComparison.intertwines,
      `HodgeConjecture.QuadricComparison.mixed_zero,
      `HodgeConjecture.QuadricComparison.off_not_in_range,
      `HodgeConjecture.QuadricComparison.vanishes_iff,
      `HodgeConjecture.QuadricComparison.residual_line,
      `HodgeConjecture.QuadricVanishingCycle.common_chart,
      `HodgeConjecture.QuadricVanishingCycle.return_chart,
      `HodgeConjecture.QuadricVanishingCycle.geometric_difference,
      `HodgeConjecture.QuadricVanishingCycle.geometric_kernel,
      `HodgeConjecture.QuadricVanishingCycle.recover,
      `HodgeConjecture.QuadricVanishingCycle.chow_iff,
      `HodgeConjecture.QuadricVanishingCycle.chow_unique,
      `HodgeConjecture.QuadricVanishingCycle.supported_unique,
      `HodgeConjecture.QuadricVanishingCycle.graph_detects,
      `HodgeConjecture.QuadricRulingPush.map_firstFiber,
      `HodgeConjecture.QuadricRulingPush.map_secondFiber,
      `HodgeConjecture.QuadricRulingPush.image_first,
      `HodgeConjecture.QuadricRulingPush.image_second,
      `HodgeConjecture.QuadricRulingPush.degree,
      `HodgeConjecture.QuadricRulingPush.push_firstCycle,
      `HodgeConjecture.QuadricRulingPush.push_secondCycle,
      `HodgeConjecture.QuadricRulingPush.RulingCycles,
      `HodgeConjecture.QuadricRulingPush.cyclePush,
      `HodgeConjecture.QuadricRulingPush.cycleSection,
      `HodgeConjecture.QuadricRulingPush.class_cycleSection,
      `HodgeConjecture.QuadricRulingPush.cycleSection_injective,
      `HodgeConjecture.QuadricRulingPush.push_cycleSection,
      `HodgeConjecture.QuadricRulingPush.cycleSection_coordinates,
      `HodgeConjecture.QuadricRulingPush.push_fiberCycle,
      `HodgeConjecture.QuadricRulingPush.push,
      `HodgeConjecture.QuadricRulingPush.class_cyclePush,
      `HodgeConjecture.QuadricRulingPush.push_section,
      `HodgeConjecture.QuadricRulingPush.push_first,
      `HodgeConjecture.QuadricRulingPush.push_second,
      `HodgeConjecture.QuadricRulingPush.push_eq_swapChow,
      `HodgeConjecture.QuadricRulingPush.realize_push,
      `HodgeConjecture.QuadricSheetExchange.range_residual_eq,
      `HodgeConjecture.QuadricSheetExchange.reversePair_eq_reverseMap,
      `HodgeConjecture.QuadricSheetExchange.exchange,
      `HodgeConjecture.QuadricSheetExchange.exchange_entries,
      `HodgeConjecture.QuadricSheetExchange.exchange_convolution,
      `HodgeConjecture.QuadricSheetExchange.exchange_involutive,
      `HodgeConjecture.QuadricSheetExchange.exchange_residual,
      `HodgeConjecture.QuadricSheetExchange.exchange_eq_reversePair,
      `HodgeConjecture.QuadricSheetExchange.exchange_ne_reversePair,
      `HodgeConjecture.QuadricSheetExchange.off_eq_edges,
      `HodgeConjecture.QuadricSheetExchange.quadratic_eq_neg_off,
      `HodgeConjecture.QuadricSheetExchange.cubic_eq_neg_alt,
      `HodgeConjecture.QuadricRulingRepresentatives.Plane,
      `HodgeConjecture.QuadricRulingRepresentatives.Sheets,
      `HodgeConjecture.QuadricRulingRepresentatives.Supported,
      `HodgeConjecture.QuadricRulingRepresentatives.source,
      `HodgeConjecture.QuadricRulingRepresentatives.graphPush,
      `HodgeConjecture.QuadricRulingRepresentatives.source_apply,
      `HodgeConjecture.QuadricRulingRepresentatives.graphPush_entries,
      `HodgeConjecture.QuadricRulingRepresentatives.graphPush_source,
      `HodgeConjecture.QuadricRulingRepresentatives.source_graphPush,
      `HodgeConjecture.QuadricRulingRepresentatives.graphPush_mem,
      `HodgeConjecture.QuadricRulingRepresentatives.sourceEquiv,
      `HodgeConjecture.QuadricRulingRepresentatives.twoCoordinates,
      `HodgeConjecture.QuadricRulingRepresentatives.coefficients,
      `HodgeConjecture.QuadricRulingRepresentatives.coefficients_apply,
      `HodgeConjecture.QuadricRulingRepresentatives.coefficients_reverse,
      `HodgeConjecture.QuadricRulingRepresentatives.chow,
      `HodgeConjecture.QuadricRulingRepresentatives.lift,
      `HodgeConjecture.QuadricRulingRepresentatives.betti,
      `HodgeConjecture.QuadricRulingRepresentatives.betti_transfer,
      `HodgeConjecture.QuadricRulingRepresentatives.betti_apply,
      `HodgeConjecture.QuadricRulingRepresentatives.chow_square,
      `HodgeConjecture.QuadricRulingRepresentatives.supported_square,
      `HodgeConjecture.QuadricRulingRepresentatives.chow_reverse,
      `HodgeConjecture.QuadricRulingRepresentatives.lift_apply,
      `HodgeConjecture.QuadricRulingRepresentatives.lift_reverse,
      `HodgeConjecture.QuadricRulingRepresentatives.betti_reverse,
      `HodgeConjecture.QuadricRulingRepresentatives.chowEquiv,
      `HodgeConjecture.QuadricRulingRepresentatives.chowEquiv_apply,
      `HodgeConjecture.QuadricRulingRepresentatives.bettiEquiv,
      `HodgeConjecture.QuadricRulingRepresentatives.bettiEquiv_apply,
      `HodgeConjecture.QuadricRulingRepresentatives.forget_lift_equiv,
      `HodgeConjecture.QuadricRulingRepresentatives.liftEquiv,
      `HodgeConjecture.QuadricRulingRepresentatives.liftEquiv_apply,
      `HodgeConjecture.QuadricRulingRepresentatives.recover_chow,
      `HodgeConjecture.QuadricRulingRepresentatives.recover_betti,
      `HodgeConjecture.QuadricRulingRepresentatives.recover_lift,
      `HodgeConjecture.QuadricRulingRepresentatives.chow_unique,
      `HodgeConjecture.QuadricRulingRepresentatives.supported_unique,
      `HodgeConjecture.QuadricRulingTransport.cycle,
      `HodgeConjecture.QuadricRulingTransport.cycle_class,
      `HodgeConjecture.QuadricRulingTransport.coordinates_betti,
      `HodgeConjecture.QuadricRulingTransport.cycle_betti,
      `HodgeConjecture.QuadricRulingTransport.coefficients_exchange,
      `HodgeConjecture.QuadricRulingTransport.cycle_exchange,
      `HodgeConjecture.QuadricRulingTransport.chow_exchange,
      `HodgeConjecture.QuadricRulingTransport.lift_exchange,
      `HodgeConjecture.QuadricRulingTransport.betti_exchange,
      `HodgeConjecture.QuadricRulingTransport.cycle_unique,
      `HodgeConjecture.QuadricRulingTransport.covers,
      `HodgeConjecture.QuadricRulingTransport.zero_obstruction,
      `HodgeConjecture.QuadricRulingTransport.vanishes,
      `HodgeConjecture.QuadricRulingTransport.lift_edges,
      `HodgeConjecture.QuadricRulingTransport.chow_edges,
      `HodgeConjecture.QuadricRulingTransport.coefficients_off,
      `HodgeConjecture.QuadricRulingTransport.coefficients_alt,
      `HodgeConjecture.QuadricRulingTransport.betti_off,
      `HodgeConjecture.QuadricRulingTransport.betti_alt,
      `HodgeConjecture.QuadricRulingTransport.chow_quadratic,
      `HodgeConjecture.QuadricRulingTransport.lift_quadratic,
      `HodgeConjecture.QuadricRulingTransport.chow_cubic,
      `HodgeConjecture.QuadricRulingTransport.lift_cubic,
      `HodgeConjecture.QuadricRulingTransport.betti_cubic,
      `HodgeConjecture.QuadricRulingTransport.betti_quadratic,
      `HodgeConjecture.QuadricRulingTransport.cubic_graph_test,
      `HodgeConjecture.QuadricRulingTransport.cubic_vanishing_cycle,
      `HodgeConjecture.QuadricRulingTransport.cubic_specialization,
      `HodgeConjecture.QuadricRulingTransport.quadratic_specialization,
      `HodgeConjecture.QuadricRulingTransport.specialization_iff_alternating,
      `HodgeConjecture.QuadricRulingTransport.betti_graph_residual,
      `HodgeConjecture.QuadricRulingTransport.fromGraphs,
      `HodgeConjecture.QuadricRulingTransport.fromGraphs_mem,
      `HodgeConjecture.QuadricRulingTransport.fromGraphs_coefficients,
      `HodgeConjecture.QuadricRulingTransport.realize_fromGraphs,
      `HodgeConjecture.QuadricRulingTransport.fromGraphs_betti,
      `HodgeConjecture.QuadricRulingTransport.cycle_fromGraphs,
      `HodgeConjecture.ResidualTransport.ker_eq_range_iff,
      `HodgeConjecture.ResidualTransport.map_range,
      `HodgeConjecture.ResidualTransport.range_eq_map_iff,
      `HodgeConjecture.ResidualTransport.range_eq_map_iff_sup,
      `HodgeConjecture.ResidualTransport.vanishing_iff,
      `HodgeConjecture.ResidualTransport.ker_eq_map_iff,
      `HodgeConjecture.ResidualTransport.onRange,
      `HodgeConjecture.ResidualTransport.onRange_surjective_iff,
      `HodgeConjecture.ResidualTransport.onRange_injective_iff,
      `HodgeConjecture.ResidualTransport.quotientEquiv,
      `HodgeConjecture.ResidualTransport.equiv,
      `HodgeConjecture.QuadricResidualTransport.alg_idempotent,
      `HodgeConjecture.QuadricResidualTransport.square,
      `HodgeConjecture.QuadricResidualTransport.alg_range,
      `HodgeConjecture.QuadricResidualTransport.coverage,
      `HodgeConjecture.QuadricResidualTransport.betti_image,
      `HodgeConjecture.QuadricResidualTransport.faithful,
      `HodgeConjecture.QuadricResidualTransport.bettiEquiv,
      `HodgeConjecture.QuadricResidualTransport.bettiEquiv_apply,
      `HodgeConjecture.QuadricResidualTransport.bettiEquiv_symm,
      `HodgeConjecture.QuadricResidualTransport.specialize_comparison,
      `HodgeConjecture.QuadricResidualTransport.sp_comparison,
      `HodgeConjecture.ResidualTransport.map_mkQ_le_iff,
      `HodgeConjecture.ResidualTransport.map_mkQ_eq_iff,
      `HodgeConjecture.ResidualTransport.cover_iff_eq_sup_inf,
      `HodgeConjecture.ResidualTransport.le_iff_inf_le_of_cover,
      `HodgeConjecture.ResidualTransport.le_iff_of_mutual_cover,
      `HodgeConjecture.ResidualTransport.le_range_iff_projected_kernels,
      `HodgeConjecture.QuadricResidualTransport.restricted_image,
      `HodgeConjecture.QuadricResidualTransport.alternating_source,
      `HodgeConjecture.QuadricResidualTransport.projected_image,
      `HodgeConjecture.QuadricResidualTransport.kernel_iff_vanishes,
      `HodgeConjecture.QuadricResidualTransport.full_not_le_kernel,
      `HodgeConjecture.SpecializationCoverage.cover_iff_map_le,
      `HodgeConjecture.SpecializationCoverage.cover_iff_dual,
      `HodgeConjecture.SpecializationCoverage.cover_iff_common_descent,
      `HodgeConjecture.SpecializationCoverage.cover_of_invariant_tests,
      `HodgeConjecture.SingularSpecialization.descends_iff,
      `HodgeConjecture.SingularSpecialization.cover_iff_pullbacks,
      `HodgeConjecture.SingularSpecialization.cover_iff_pullback,
      `HodgeConjecture.QuadricCoverage.sum_pairing,
      `HodgeConjecture.QuadricCoverage.cone_detected,
      `HodgeConjecture.QuadricCoverage.homology_cover,
      `HodgeConjecture.QuadricCoverage.homology_split,
      `HodgeConjecture.QuadricCoverage.sum_algebraic,
      `HodgeConjecture.QuadricCoverage.remainder,
      `HodgeConjecture.QuadricCoverage.betti_split,
      `HodgeConjecture.QuadricCoverage.specialization_cover,
      `HodgeConjecture.QuadricCoverage.signed_outside,
      `HodgeConjecture.QuadricCoverage.algebraic,
      `HodgeConjecture.QuadricHodgeTarget.product_smooth,
      `HodgeConjecture.QuadricHodgeTarget.invariant_detected,
      `HodgeConjecture.QuadricHodgeTarget.specialize_swap,
      `HodgeConjecture.QuadricHodgeTarget.target,
      `HodgeConjecture.QuadricResidualSupport.graph_kernel_span,
      `HodgeConjecture.CommonFixed.variations,
      `HodgeConjecture.CommonFixed.fixedDual,
      `HodgeConjecture.CommonFixed.mem_fixedDual,
      `HodgeConjecture.CommonFixed.fixedDual_eq,
      `HodgeConjecture.CommonFixed.cover_iff,
      `HodgeConjecture.CommonFixed.fixedDual_eq_pullbacks_iff,
      `HodgeConjecture.CommonFixed.specialization_cover_iff,
      `HodgeConjecture.CommonFixed.direction_mem,
      `HodgeConjecture.CommonFixed.direction_of_path,
      `HodgeConjecture.CommonFixed.variations_le,
      `HodgeConjecture.CommonFixed.fixedDual_eq_span_annihilator,
      `HodgeConjecture.CommonFixed.variations_le_range,
      `HodgeConjecture.SplitCommonFixed.action,
      `HodgeConjecture.SplitCommonFixed.edge_mem_iff,
      `HodgeConjecture.SplitCommonFixed.variations_le_residual,
      `HodgeConjecture.SplitCommonFixed.variations_eq_iff,
      `HodgeConjecture.SplitCommonFixed.fixedDual_eq_diagonal_iff,
      `HodgeConjecture.SplitCommonFixed.flips_iff,
      `HodgeConjecture.GeometricHodge.at_of_reachable_variations,
      `HodgeConjecture.SingularSpecialization.evaluation_mem_fixedDual,
      `HodgeConjecture.SingularSpecialization.common_fixed_iff,
      `HodgeConjecture.SingularSpecialization.variations_eq_kernels_iff,
      `HodgeConjecture.QuadricCommonFixed.monodromy_from_chart,
      `HodgeConjecture.QuadricCommonFixed.homology_fixed,
      `HodgeConjecture.QuadricCommonFixed.betti_fixed,
      `HodgeConjecture.QuadricCommonFixed.reflection,
      `HodgeConjecture.QuadricCommonFixed.target_of_one,
      `HodgeConjecture.QuadricCommonFixed.target,
      `HodgeConjecture.QuadricRestricted.liftReading,
      `HodgeConjecture.QuadricRestricted.liftReading_apply,
      `HodgeConjecture.QuadricRestricted.sectionOn,
      `HodgeConjecture.QuadricRestricted.correct_eq_sign,
      `HodgeConjecture.QuadricRestricted.cancellation,
      `HodgeConjecture.QuadricRestricted.restricted_image,
      `HodgeConjecture.QuadricRestricted.corrected_vanishes,
      `HodgeConjecture.QuadricFixedDiagonal.diagonal,
      `HodgeConjecture.QuadricFixedDiagonal.exchange,
      `HodgeConjecture.QuadricFixedDiagonal.diagonal_fst,
      `HodgeConjecture.QuadricFixedDiagonal.diagonal_snd,
      `HodgeConjecture.QuadricFixedDiagonal.diagonal_over,
      `HodgeConjecture.QuadricFixedDiagonal.exchange_fst,
      `HodgeConjecture.QuadricFixedDiagonal.exchange_snd,
      `HodgeConjecture.QuadricFixedDiagonal.exchange_over,
      `HodgeConjecture.QuadricFixedDiagonal.exchange_comp,
      `HodgeConjecture.QuadricFixedDiagonal.fixed_iff,
      `HodgeConjecture.QuadricFixedDiagonal.diagonal_exchange,
      `HodgeConjecture.QuadricFixedDiagonal.fixed_iff_unique,
      `HodgeConjecture.QuadricFixedDiagonal.fixed_isLimit,
      `HodgeConjecture.QuadricFixedDiagonal.diagonal_closed,
      `HodgeConjecture.QuadricDiagonalBetti.diagonalPullback,
      `HodgeConjecture.QuadricDiagonalBetti.graph_id,
      `HodgeConjecture.QuadricDiagonalBetti.pullback_coordinate,
      `HodgeConjecture.QuadricDiagonalBetti.pullback_kernel_test,
      `HodgeConjecture.QuadricDiagonalBetti.range_difference,
      `HodgeConjecture.QuadricDiagonalBetti.pullback_kernel_delta,
      `HodgeConjecture.QuadricDiagonalBetti.pullback_kernel_specialize,
      `HodgeConjecture.QuadricDiagonalBetti.pullback_kernel_collision,
      `HodgeConjecture.QuadricDiagonalBetti.difference_first,
      `HodgeConjecture.QuadricDiagonalBetti.difference_first_ne_zero,
      `HodgeConjecture.QuadricDiagonalBetti.rulings_difference_first,
      `HodgeConjecture.EtaleAdic.Tower.Coordinates,
      `HodgeConjecture.EtaleAdic.Tower.Coordinates.representative,
      `HodgeConjecture.EtaleAdic.Tower.Coordinates.representative_dvd,
      `HodgeConjecture.EtaleAdic.Tower.Coordinates.value,
      `HodgeConjecture.EtaleAdic.Tower.Coordinates.reduce_value,
      `HodgeConjecture.EtaleAdic.Tower.Coordinates.integralEquiv,
      `HodgeConjecture.EtaleAdic.Tower.Coordinates.integralEquiv_mod,
      `HodgeConjecture.EtaleAdic.Tower.Coordinates.rationalEquiv,
      `HodgeConjecture.EtaleAdic.Tower.Coordinates.rationalEquiv_tmul,
      `HodgeConjecture.EtaleAdic.Tower,
      `HodgeConjecture.EtaleAdic.Tower.residueModule,
      `HodgeConjecture.EtaleAdic.Tower.stageModule,
      `HodgeConjecture.EtaleAdic.Tower.stage_smul,
      `HodgeConjecture.EtaleAdic.Tower.compatible,
      `HodgeConjecture.EtaleAdic.Tower.limit,
      `HodgeConjecture.EtaleAdic.Tower.map,
      `HodgeConjecture.EtaleAdic.Tower.map_apply,
      `HodgeConjecture.EtaleAdic.Tower.map_id,
      `HodgeConjecture.EtaleAdic.Tower.map_comp,
      `HodgeConjecture.EtaleCohomology.SiteSheaf,
      `HodgeConjecture.EtaleCohomology.grothendieck,
      `HodgeConjecture.EtaleCohomology.free,
      `HodgeConjecture.EtaleCohomology.cohomology,
      `HodgeConjecture.EtaleCohomology.H,
      `HodgeConjecture.EtaleCohomology.killed,
      `HodgeConjecture.EtaleCohomology.OverSum.family,
      `HodgeConjecture.EtaleCohomology.OverSum.pull,
      `HodgeConjecture.EtaleCohomology.OverSum.ι_pull,
      `HodgeConjecture.EtaleCohomology.OverSum.ι_pull_assoc,
      `HodgeConjecture.EtaleCohomology.OverSum.presheaf,
      `HodgeConjecture.EtaleCohomology.overSum,
      `HodgeConjecture.EtaleCohomology.overSum_preservesMonomorphisms,
      `HodgeConjecture.EtaleCohomology.OverSum.homEquiv,
      `HodgeConjecture.EtaleCohomology.overSumAdj,
      `HodgeConjecture.EtaleCohomology.overSheaf,
      `HodgeConjecture.EtaleCohomology.smallSheaf,
      `HodgeConjecture.EtaleCohomology.flat,
      `HodgeConjecture.EtaleCohomology.continuous,
      `HodgeConjecture.EtaleCohomology.cocontinuous,
      `HodgeConjecture.EtaleCohomology.restrictOver,
      `HodgeConjecture.EtaleCohomology.overToSmall,
      `HodgeConjecture.EtaleCohomology.restrictSmall,
      `HodgeConjecture.EtaleCohomology.extendSmall,
      `HodgeConjecture.EtaleCohomology.extendSmallAdj,
      `HodgeConjecture.EtaleCohomology.restrictOver_preservesFiniteLimits,
      `HodgeConjecture.EtaleCohomology.restrictOver_preservesFiniteColimits,
      `HodgeConjecture.EtaleCohomology.overToSmall_preservesFiniteLimits,
      `HodgeConjecture.EtaleCohomology.overToSmall_preservesFiniteColimits,
      `HodgeConjecture.EtaleCohomology.restrictSmall_preservesFiniteLimits,
      `HodgeConjecture.EtaleCohomology.restrictSmall_preservesFiniteColimits,
      `HodgeConjecture.EtaleCohomology.extendSmall_preservesFiniteColimits,
      `HodgeConjecture.EtaleCohomology.extendSmall_preservesFiniteLimits,
      `HodgeConjecture.EtaleCohomology.extendOver,
      `HodgeConjecture.EtaleCohomology.extendOverAdj,
      `HodgeConjecture.EtaleCohomology.extendOver_preservesFiniteColimits,
      `HodgeConjecture.EtaleCohomology.extendOver_preservesMonomorphisms,
      `HodgeConjecture.EtaleCohomology.extendOver_preservesFiniteLimits,
      `HodgeConjecture.EtaleCohomology.extendToBig,
      `HodgeConjecture.EtaleCohomology.bigSmallAdj,
      `HodgeConjecture.EtaleCohomology.extendToBig_preservesFiniteLimits,
      `HodgeConjecture.EtaleCohomology.extendToBig_preservesFiniteColimits,
      `HodgeConjecture.EtaleCohomology.extendToBig_additive,
      `HodgeConjecture.EtaleCohomology.restrictSmall_additive,
      `HodgeConjecture.EtaleCohomology.smallGrothendieck,
      `HodgeConjecture.EtaleCohomology.smallZ,
      `HodgeConjecture.EtaleCohomology.extendedSections,
      `HodgeConjecture.EtaleCohomology.extendedSections_comp,
      `HodgeConjecture.EtaleCohomology.extendedZIso,
      `HodgeConjecture.EtaleCohomology.bigSmall,
      `HodgeConjecture.EtaleCohomology.bigSmall_natural,
      `HodgeConjecture.EtaleTate.smallSheafify,
      `HodgeConjecture.EtaleTate.restrictSheafifyIso,
      `HodgeConjecture.EtaleTate.smallMu,
      `HodgeConjecture.EtaleTate.smallTransition,
      `HodgeConjecture.EtaleTate.restrictMuIso,
      `HodgeConjecture.EtaleTate.restrictMuIso_natural,
      `HodgeConjecture.EtaleTate.smallMu_killed,
      `HodgeConjecture.EtaleAdic.Tower.limitEquiv,
      `HodgeConjecture.EtaleTate.smallH,
      `HodgeConjecture.EtaleTate.changeCoefficients,
      `HodgeConjecture.EtaleTate.stageEquiv,
      `HodgeConjecture.EtaleTate.stageEquiv_step,
      `HodgeConjecture.EtaleTate.smallTower,
      `HodgeConjecture.EtaleTate.integralEquiv,
      `HodgeConjecture.EtaleTate.integralEquiv_apply,
      `HodgeConjecture.EtaleTate.rationalEquiv,
      `HodgeConjecture.QuadricEtale.SmallLineCoordinates,
      `HodgeConjecture.QuadricEtale.SmallQuadricBound,
      `HodgeConjecture.QuadricEtale.lineCoordinatesOfSmall,
      `HodgeConjecture.QuadricEtale.quadricBound_of_small,
      `HodgeConjecture.QuadricEtale.vanishing_line_of_small,
      `HodgeConjecture.EtaleAdic.Tower.multiples,
      `HodgeConjecture.EtaleAdic.Tower.multiples_apply,
      `HodgeConjecture.EtaleAdic.Tower.multiples_injective,
      `HodgeConjecture.EtaleAdic.Tower.smul_eq_zero_of_order,
      `HodgeConjecture.EtaleAdic.Tower.one_tmul_ne_zero,
      `HodgeConjecture.EtaleAdic.Tower.multiplesEquiv,
      `HodgeConjecture.EtaleAdic.Tower.coordinatesOfOrder,
      `HodgeConjecture.EtaleAdic.Tower.coordinatesOfOrder_apply,
      `HodgeConjecture.EtaleAdic.Tower.Coordinates.rationalEquiv_symm_one,
      `HodgeConjecture.EtaleCohomology.sigma_sections_bijective,
      `HodgeConjecture.EtaleCohomology.imageSieve_sigma,
      `HodgeConjecture.EtaleCohomology.affine_lift,
      `HodgeConjecture.EtaleCohomology.IsCechOneCocycle,
      `HodgeConjecture.EtaleCohomology.CechOneTrivial,
      `HodgeConjecture.EtaleCohomology.lift_of_cech_one,
      `HodgeConjecture.EtaleCohomology.first_subsingleton_of_lifts,
      `HodgeConjecture.EtaleTate.UnitDescent.face12,
      `HodgeConjecture.EtaleTate.UnitDescent.face13,
      `HodgeConjecture.EtaleTate.UnitDescent.face23,
      `HodgeConjecture.EtaleTate.UnitDescent.face12_tmul,
      `HodgeConjecture.EtaleTate.UnitDescent.face13_tmul,
      `HodgeConjecture.EtaleTate.UnitDescent.face23_apply,
      `HodgeConjecture.EtaleTate.UnitDescent.IsCocycle,
      `HodgeConjecture.EtaleTate.UnitDescent.IsCocycle.inv,
      `HodgeConjecture.EtaleTate.UnitDescent.difference,
      `HodgeConjecture.EtaleTate.UnitDescent.mem_ker_difference,
      `HodgeConjecture.EtaleTate.UnitDescent.IsCocycle.span_ker_eq_top,
      `HodgeConjecture.EtaleTate.UnitDescent.mul_mem_range,
      `HodgeConjecture.EtaleTate.UnitDescent.IsCocycle.exists_unit,
      `HodgeConjecture.EtaleTate.UnitDescent.exists_unit_of_cocycle,
      `HodgeConjecture.EtaleTate.unitsFunctor,
      `HodgeConjecture.EtaleTate.unitsPresheaf,
      `HodgeConjecture.EtaleTate.bigUnits,
      `HodgeConjecture.EtaleTate.smallUnits,
      `HodgeConjecture.EtaleTate.restrictUnitsIso,
      `HodgeConjecture.EtaleTate.gamma_isSheaf,
      `HodgeConjecture.EtaleTate.units_isSheaf,
      `HodgeConjecture.EtaleTate.bigUnitsIso,
      `HodgeConjecture.EtaleTate.Kummer.rootRing,
      `HodgeConjecture.EtaleTate.Kummer.root_pow,
      `HodgeConjecture.EtaleTate.Kummer.root_unit,
      `HodgeConjecture.EtaleTate.Kummer.root_etale,
      `HodgeConjecture.EtaleTate.Kummer.root_faithful,
      `HodgeConjecture.EtaleTate.Kummer.affinization_comp,
      `HodgeConjecture.EtaleTate.Kummer.exists_finite_cover,
      `HodgeConjecture.EtaleTate.exists_root_cover,
      `HodgeConjecture.EtaleTate.root_sieve_mem,
      `HodgeConjecture.EtaleTate.rootsInclusion,
      `HodgeConjecture.EtaleTate.rootsInclusion_mono,
      `HodgeConjecture.EtaleTate.unitsPower_apply,
      `HodgeConjecture.EtaleTate.kummerPresheaf,
      `HodgeConjecture.EtaleTate.kummerPresheaf_exact,
      `HodgeConjecture.EtaleTate.rootsInclusion_power,
      `HodgeConjecture.EtaleTate.unitsPower_epi,
      `HodgeConjecture.EtaleTate.smallSheafify_additive,
      `HodgeConjecture.EtaleTate.kummerSequence,
      `HodgeConjecture.EtaleTate.kummerSequence_exact,
      `HodgeConjecture.EtaleTate.kummerSequence_g,
      `HodgeConjecture.EtaleTate.kummerStep,
      `HodgeConjecture.EtaleTate.unitsEquiv,
      `HodgeConjecture.EtaleTate.boundary,
      `HodgeConjecture.EtaleTate.boundary_step,
      `HodgeConjecture.EtaleTate.unitsPower_map,
      `HodgeConjecture.EtaleTate.boundary_zero_iff,
      `HodgeConjecture.EtaleTate.kummer,
      `HodgeConjecture.EtaleTate.stage_kummer,
      `HodgeConjecture.EtaleTate.kummer_step,
      `HodgeConjecture.EtaleTate.kummer_zero_iff,
      `HodgeConjecture.EtaleTate.firstChern,
      `HodgeConjecture.EtaleTate.firstChern_apply,
      `HodgeConjecture.EtaleLine.freeSections_pull,
      `HodgeConjecture.EtaleLine.free_mono,
      `HodgeConjecture.EtaleLine.free_pushout,
      `HodgeConjecture.EtaleLine.square,
      `HodgeConjecture.EtaleLine.charts_cover,
      `HodgeConjecture.EtaleLine.charts,
      `HodgeConjecture.EtaleLine.charts_shortExact,
      `HodgeConjecture.EtaleLine.Overlap,
      `HodgeConjecture.EtaleLine.Chart,
      `HodgeConjecture.EtaleLine.freeSectionsAdd,
      `HodgeConjecture.EtaleLine.boundary,
      `HodgeConjecture.EtaleLine.boundary_apply,
      `HodgeConjecture.EtaleLine.boundary_zero,
      `HodgeConjecture.EtaleLine.divisor_of_boundary,
      `HodgeConjecture.EtaleLine.affineUnits,
      `HodgeConjecture.EtaleLine.affineUnits_specMap,
      `HodgeConjecture.EtaleLine.coordinate,
      `HodgeConjecture.EtaleLine.hyperplane,
      `HodgeConjecture.EtaleLine.dvd_of_laurent,
      `HodgeConjecture.EtaleLine.value,
      `HodgeConjecture.EtaleLine.value_add,
      `HodgeConjecture.EtaleLine.value_nsmul,
      `HodgeConjecture.EtaleLine.value_coordinate,
      `HodgeConjecture.EtaleLine.value_first,
      `HodgeConjecture.EtaleLine.value_second,
      `HodgeConjecture.EtaleLine.value_boundary_zero,
      `HodgeConjecture.EtaleLine.nsmul_hyperplane_eq_zero_iff,
      `HodgeConjecture.EtaleLine.hyperplane_ne_zero,
      `HodgeConjecture.EtaleLine.charts_torsion,
      `HodgeConjecture.EtaleLine.dvd_of_nsmul_hyperplane,
      `HodgeConjecture.EtaleLine.cechOneTrivial_of_pid,
      `HodgeConjecture.EtaleLine.affine_pid,
      `HodgeConjecture.EtaleLine.chart_subsingleton,
      `HodgeConjecture.EtaleLine.integralHyperplane,
      `HodgeConjecture.EtaleLine.rationalHyperplane,
      `HodgeConjecture.EtaleLine.hyperplane_order,
      `HodgeConjecture.EtaleLine.rationalHyperplane_ne_zero,
      `HodgeConjecture.EtaleLine.LineBound,
      `HodgeConjecture.EtaleLine.coordinates,
      `HodgeConjecture.EtaleLine.coordinates_apply,
      `HodgeConjecture.EtaleLine.coordinates_symm_one,
      `HodgeConjecture.QuadricEtale.normalizedCycle,
      `HodgeConjecture.QuadricEtale.normalizedCycle_ne_zero,
      `HodgeConjecture.QuadricEtale.normalizedCycle_properties,
      `HodgeConjecture.QuadricEtale.kummerPair,
      `HodgeConjecture.QuadricEtale.kummerPair_injective,
      `HodgeConjecture.QuadricEtale.kummerPair_bijective,
      `HodgeConjecture.QuadricEtale.lineBound_of_quadric,
      `HodgeConjecture.QuadricEtale.normalized_vanishing_line,
      `HodgeConjecture.QuadricBettiEtale.normalized_injective,
      `HodgeConjecture.QuadricBettiEtale.normalized_delta,
      `HodgeConjecture.QuadricBettiEtale.normalized_preimage_kernel,
      `HodgeConjecture.QuadricBettiEtale.normalized_bijective,
      `HodgeConjecture.EtaleTate.rootsLevelInclusion,
      `HodgeConjecture.EtaleTate.rootsLevelInclusion_mono,
      `HodgeConjecture.EtaleTate.rootsPresheafSequence,
      `HodgeConjecture.EtaleTate.rootsPresheafSequence_exact,
      `HodgeConjecture.EtaleTate.smallTransition_epi,
      `HodgeConjecture.EtaleTate.rootsSequence,
      `HodgeConjecture.EtaleTate.rootsSequence_exact,
      `HodgeConjecture.EtaleTate.smallH_bound,
      `HodgeConjecture.EtaleLine.lineBound_of_prime,
      `HodgeConjecture.QuadricEtale.PrimeQuadricBound,
      `HodgeConjecture.QuadricEtale.smallQuadricBound_iff_prime,
      `HodgeConjecture.QuadricEtale.primeBound_iff_kummerPair_surjective,
      `HodgeConjecture.QuadricEtale.normalized_vanishing_line_of_prime,
      `HodgeConjecture.EtaleLine.cechOneTrivial_of_ufd,
      `HodgeConjecture.EtaleTate.UnitDescent.IsCocycle.ker_mul_ker_inv,
      `HodgeConjecture.EtaleTate.UnitDescent.IsCocycle.exists_unit_of_subsingleton_pic,
      `HodgeConjecture.EtaleTate.UnitDescent.exists_unit_of_cocycle_ufd,
      `HodgeConjecture.EtaleLine.affine_ufd,
      `HodgeConjecture.EtaleLine.affine_polynomial,
      `HodgeConjecture.EtaleLine.affine_cylinder,
      `HodgeConjecture.EtaleTate.unitsEquiv₂,
      `HodgeConjecture.EtaleTate.kummerObstruction,
      `HodgeConjecture.EtaleTate.unitsEquiv₂_obstruction,
      `HodgeConjecture.EtaleTate.kummerObstruction_zero_iff,
      `HodgeConjecture.EtaleTate.exists_kummerObstruction_iff,
      `HodgeConjecture.EtaleTate.kummer_surjective_iff,
      `HodgeConjecture.EtaleTate.unitsEquiv₀,
      `HodgeConjecture.EtaleTate.unitsBoundary,
      `HodgeConjecture.EtaleTate.kummerUnits,
      `HodgeConjecture.EtaleTate.stage_kummerUnits,
      `HodgeConjecture.EtaleTate.kummerUnits_surjective,
      `HodgeConjecture.EtaleTate.kummerUnits_zero_iff,
      `HodgeConjecture.EtaleTate.mu_sections_surjective,
      `HodgeConjecture.EtalePair.pairKernel,
      `HodgeConjecture.EtalePair.mem_pairKernel,
      `HodgeConjecture.EtalePair.sequence,
      `HodgeConjecture.EtalePair.sequence_shortExact,
      `HodgeConjecture.EtalePair.boundary,
      `HodgeConjecture.EtalePair.exists_boundary_iff,
      `HodgeConjecture.EtalePair.range_boundary,
      `HodgeConjecture.EtalePair.finite_pairKernel,
      `HodgeConjecture.EtalePair.card_pairKernel_le,
      `HodgeConjecture.EtalePair.boundary_injective,
      `HodgeConjecture.EtalePair.first_eq_zero,
      `HodgeConjecture.EtaleRuling.Laurent,
      `HodgeConjecture.EtaleRuling.laurent_unit,
      `HodgeConjecture.EtaleRuling.laurent_representative,
      `HodgeConjecture.EtaleRuling.pt,
      `HodgeConjecture.EtaleRuling.line,
      `HodgeConjecture.EtaleRuling.pL,
      `HodgeConjecture.EtaleRuling.pA,
      `HodgeConjecture.EtaleRuling.pG,
      `HodgeConjecture.EtaleRuling.overY,
      `HodgeConjecture.EtaleRuling.baseMap,
      `HodgeConjecture.EtaleRuling.baseMap_pb,
      `HodgeConjecture.EtaleRuling.left,
      `HodgeConjecture.EtaleRuling.right,
      `HodgeConjecture.EtaleRuling.fromX,
      `HodgeConjecture.EtaleRuling.fromY,
      `HodgeConjecture.EtaleRuling.coverSquare,
      `HodgeConjecture.EtaleRuling.left_mono,
      `HodgeConjecture.EtaleRuling.right_mono,
      `HodgeConjecture.EtaleRuling.coverSquare_pb,
      `HodgeConjecture.EtaleRuling.coverSquare_mem,
      `HodgeConjecture.EtaleRuling.oneG,
      `HodgeConjecture.EtaleRuling.pG_eq,
      `HodgeConjecture.EtaleRuling.oneG_over,
      `HodgeConjecture.EtaleRuling.atOne,
      `HodgeConjecture.EtaleRuling.atOneA,
      `HodgeConjecture.EtaleRuling.atOneA_fst,
      `HodgeConjecture.EtaleRuling.cylinder,
      `HodgeConjecture.EtaleRuling.twoTorus,
      `HodgeConjecture.EtaleRuling.plane,
      `HodgeConjecture.EtaleRuling.polynomialIso,
      `HodgeConjecture.EtaleRuling.cylinderIso,
      `HodgeConjecture.EtaleRuling.planeIso,
      `HodgeConjecture.EtaleRuling.torusPoint,
      `HodgeConjecture.EtaleRuling.torusIntegral,
      `HodgeConjecture.EtaleRuling.polynomial_unit,
      `HodgeConjecture.EtaleRuling.cylinder_representative,
      `HodgeConjecture.EtaleRuling.chart_power,
      `HodgeConjecture.EtaleRuling.Bounded,
      `HodgeConjecture.EtaleRuling.Bounded.of_injection,
      `HodgeConjecture.EtaleRuling.Bounded.exhaust,
      `HodgeConjecture.EtaleRuling.E,
      `HodgeConjecture.EtaleRuling.res,
      `HodgeConjecture.EtaleRuling.res_res,
      `HodgeConjecture.EtaleRuling.res_injective,
      `HodgeConjecture.EtaleRuling.bound_iso,
      `HodgeConjecture.EtaleRuling.chart_first,
      `HodgeConjecture.EtaleRuling.puncturedClass,
      `HodgeConjecture.EtaleRuling.punctured_injective,
      `HodgeConjecture.EtaleRuling.cylinder_first,
      `HodgeConjecture.EtaleRuling.cylinder_generated,
      `HodgeConjecture.EtaleRuling.punctured_bound,
      `HodgeConjecture.EtaleRuling.torus_sections,
      `HodgeConjecture.EtaleRuling.cylinder_detect,
      `HodgeConjecture.EtaleRuling.punctured_product_bound,
      `HodgeConjecture.EtaleRuling.affine_overlap_bound,
      `HodgeConjecture.EtaleRuling.projective_overlap_bound,
      `HodgeConjecture.EtaleRuling.lineKernel,
      `HodgeConjecture.EtaleRuling.line_mono_x,
      `HodgeConjecture.EtaleRuling.line_mono_y,
      `HodgeConjecture.EtaleRuling.line_kernel_bound,
      `HodgeConjecture.EtaleRuling.clutch,
      `HodgeConjecture.EtaleRuling.clutch_injective,
      `HodgeConjecture.EtaleRuling.lineClass,
      `HodgeConjecture.EtaleRuling.lineClass_injective,
      `HodgeConjecture.EtaleRuling.lineKernel_card,
      `HodgeConjecture.EtaleRuling.relativeKernel,
      `HodgeConjecture.EtaleRuling.relative_mem,
      `HodgeConjecture.EtaleRuling.liftLine,
      `HodgeConjecture.EtaleRuling.liftLine_injective,
      `HodgeConjecture.EtaleRuling.liftLine_surjective,
      `HodgeConjecture.EtaleRuling.liftLine_affine,
      `HodgeConjecture.EtaleRuling.liftLine_projective,
      `HodgeConjecture.EtaleRuling.quadric,
      `HodgeConjecture.EtaleRuling.strip,
      `HodgeConjecture.EtaleRuling.patch,
      `HodgeConjecture.EtaleRuling.corner,
      `HodgeConjecture.EtaleRuling.ChartZero,
      `HodgeConjecture.EtaleRuling.firstClass,
      `HodgeConjecture.EtaleRuling.secondClass,
      `HodgeConjecture.EtaleRuling.chartPair,
      `HodgeConjecture.EtaleRuling.chartPair_injective,
      `HodgeConjecture.EtaleRuling.chartPair_zero,
      `HodgeConjecture.EtaleRuling.chartZero_iff,
      `HodgeConjecture.EtaleRuling.chartZero_card,
      `HodgeConjecture.EtaleRuling.primeBound_iff_chartZero,
      `HodgeConjecture.EtaleRuling.kummerPair_surjective_iff_chartZero,
      `HodgeConjecture.EtaleRuling.chartMap,
      `HodgeConjecture.EtaleRuling.reverse_transition,
      `HodgeConjecture.EtaleRuling.exchangeData,
      `HodgeConjecture.EtaleRuling.chartExchange,
      `HodgeConjecture.EtaleRuling.chart_exchange,
      `HodgeConjecture.EtaleRuling.chartExchange_involutive,
      `HodgeConjecture.EtaleRuling.chartExchange_over,
      `HodgeConjecture.EtaleRuling.chart_transport,
      `HodgeConjecture.EtaleRuling.corner_fst,
      `HodgeConjecture.EtaleRuling.corner_snd,
      `HodgeConjecture.EtaleRuling.j₀,
      `HodgeConjecture.EtaleRuling.π₀,
      `HodgeConjecture.EtaleRuling.δ₀,
      `HodgeConjecture.EtaleRuling.Δ,
      `HodgeConjecture.EtaleRuling.diagonal_corner,
      `HodgeConjecture.EtaleRuling.corner_transport,
      `HodgeConjecture.EtaleRuling.collision_iff_graph,
      `HodgeConjecture.EtaleRuling.Collision,
      `HodgeConjecture.EtaleRuling.collision_iff,
      `HodgeConjecture.EtaleRuling.collision_iff_zero,
      `HodgeConjecture.EtaleRuling.ResidualCollision,
      `HodgeConjecture.EtaleRuling.residual,
      `HodgeConjecture.EtaleRuling.residual_apply,
      `HodgeConjecture.EtaleRuling.diagonal_residual,
      `HodgeConjecture.EtaleRuling.residual_idempotent,
      `HodgeConjecture.EtaleRuling.collision_iff_residual_zero,
      `HodgeConjecture.EtaleRuling.residualCollision_iff_all,
      `HodgeConjecture.EtaleRuling.primeBound_iff_corner,
      `HodgeConjecture.EtaleRuling.primeBound_iff_residualCollision,
      `HodgeConjecture.EtaleRuling.kummerPair_surjective_iff_residualCollision,
      `HodgeConjecture.EtaleRuling.normalized_vanishing_line_of_collision,
      `HodgeConjecture.EtaleRuling.plane_units_first,
      `HodgeConjecture.EtaleRuling.planeObstruction,
      `HodgeConjecture.EtaleRuling.planeObstruction_killed,
      `HodgeConjecture.EtaleRuling.planeObstruction_zero_iff,
      `HodgeConjecture.EtaleRuling.collision_iff_obstruction,
      `HodgeConjecture.EtaleRuling.primeBound_iff_planeObstruction,
      `HodgeConjecture.EtaleRuling.primeBound_of_plane_torsion_free,
      `HodgeConjecture.EtaleRuling.DiagonalKernel,
      `HodgeConjecture.EtaleRuling.diagonal_chartPair,
      `HodgeConjecture.EtaleRuling.signedChart,
      `HodgeConjecture.EtaleRuling.signedChart_injective,
      `HodgeConjecture.EtaleRuling.signedChart_iff,
      `HodgeConjecture.EtaleRuling.signedChart_card,
      `HodgeConjecture.EtaleRuling.primeBound_iff_signedChart,
      `HodgeConjecture.EtaleRuling.primeBound_iff_diagonal_card,
      `HodgeConjecture.EtaleTate.muToUnits,
      `HodgeConjecture.EtaleTate.restrict_muToUnits,
      `HodgeConjecture.EtaleTate.kummerObstruction_eq_map,
      `HodgeConjecture.EtaleTate.kummerObstruction_natural,
      `HodgeConjecture.EtaleTate.stage_kummer_mem,
      `HodgeConjecture.EtaleTate.stage_kummer_zero,
      `HodgeConjecture.EtaleLine.hyperplane_chart_zero,
      `HodgeConjecture.EtaleLine.hyperplane_mem_lineKernel,
      `HodgeConjecture.EtaleRuling.kummerChart,
      `HodgeConjecture.EtaleRuling.kummerChart_val,
      `HodgeConjecture.EtaleRuling.kummerChart_one,
      `HodgeConjecture.EtaleRuling.kummerPair_chart,
      `HodgeConjecture.EtaleRuling.range_kummerPair,
      `HodgeConjecture.EtaleRuling.signedKummer,
      `HodgeConjecture.EtaleRuling.signedKummer_val,
      `HodgeConjecture.EtaleRuling.range_signedKummer,
      `HodgeConjecture.EtaleRuling.signedKummer_iff,
      `HodgeConjecture.EtaleRuling.pQ,
      `HodgeConjecture.EtaleRuling.ChartZeroAt,
      `HodgeConjecture.EtaleRuling.kummer_chartZeroAt,
      `HodgeConjecture.EtaleRuling.kummerPair_obstruction,
      `HodgeConjecture.EtaleRuling.chartZero_iff_obstruction,
      `HodgeConjecture.EtaleRuling.detect_prime_torsion,
      `HodgeConjecture.EtaleRuling.detect_torsion,
      `HodgeConjecture.EtaleRuling.chartZeroAt_iff_obstruction,
      `HodgeConjecture.EtaleRuling.chartZeroAt_iff_kummer,
      `HodgeConjecture.EtaleRuling.primeBound_iff_torsion_free,
      `HodgeConjecture.EtaleRuling.coordinates_card,
      `HodgeConjecture.EtaleRuling.chart_bound,
      `HodgeConjecture.EtaleRuling.chartCoordinates,
      `HodgeConjecture.EtaleRuling.chartCoordinates_val,
      `HodgeConjecture.EtaleRuling.chartZeroAt_card,
      `HodgeConjecture.EtaleRuling.chartZeroAt_iff_unique,
      `HodgeConjecture.EtaleRuling.diagonal_kummerPair,
      `HodgeConjecture.EtaleRuling.signedKummerAt_iff,
      `HodgeConjecture.EtaleAdic.Tower.existsUnique_multiple,
      `HodgeConjecture.EtaleRuling.integralCycle,
      `HodgeConjecture.EtaleRuling.multiples_integralCycle,
      `HodgeConjecture.EtaleRuling.multiples_integralCycle_injective,
      `HodgeConjecture.EtaleRuling.integralCycle_restrict,
      `HodgeConjecture.EtaleRuling.integralCycle_chart,
      `HodgeConjecture.EtaleRuling.integralCycle_rational,
      `HodgeConjecture.EtaleRuling.integral_signed_iff,
      `HodgeConjecture.EtaleRuling.clear_pull_denominators,
      `HodgeConjecture.EtaleRuling.clear_chart_denominators,
      `HodgeConjecture.EtaleRuling.normalizedCycle_chart,
      `HodgeConjecture.EtaleRuling.rational_signed_iff,
      `HodgeConjecture.EtaleRuling.RationalCorner,
      `HodgeConjecture.EtaleRuling.rationalCorner_iff_all,
      `HodgeConjecture.EtaleRuling.kernel_iff_rationalCorner,
      `HodgeConjecture.EtaleRuling.normalized_vanishing_line_of_rationalCorner,
      `HodgeConjecture.EtaleCohomology.bigSmall_freeSections,
      `HodgeConjecture.EtaleCohomology.bigSmall_postcomp,
      `HodgeConjecture.EtaleCohomology.bigSmall_boundary,
      `HodgeConjecture.EtaleCohomology.bijective_of_restrict_iso,
      `HodgeConjecture.EtaleTate.bigKummer,
      `HodgeConjecture.EtaleTate.bigKummer_exact,
      `HodgeConjecture.EtaleTate.quotientToUnits,
      `HodgeConjecture.EtaleTate.quotientToUnits_mono,
      `HodgeConjecture.EtaleTate.bigKummer_g_quotientToUnits,
      `HodgeConjecture.EtaleTate.restrictBigKummer,
      `HodgeConjecture.EtaleTate.restrict_quotientToUnits,
      `HodgeConjecture.EtaleTate.stage_bigKummer_boundary,
      `HodgeConjecture.EtaleTate.kummer_of_quotient,
      `HodgeConjecture.EtaleTate.kummerUnits_of_quotient,
      `HodgeConjecture.EtaleTate.kummer_precomp,
      `HodgeConjecture.EtaleRuling.clutchAt,
      `HodgeConjecture.EtaleRuling.kummer_clutch,
      `HodgeConjecture.EtaleRuling.integralHyperplane_clutch,
      `HodgeConjecture.EtaleRuling.integralHyperplane_neg_clutch_iff,
      `HodgeConjecture.EtaleRuling.multiples_clutch,
      `HodgeConjecture.EtaleRuling.lineClass_eq_kummerChart,
      `HodgeConjecture.EtaleRuling.signedChart_lineClass,
      `HodgeConjecture.EtaleRuling.signedChart_lineClass_val,
      `HodgeConjecture.EtaleRuling.integralCycle_clutch,
      `HodgeConjecture.EtaleCohomology.freeSections,
      `HodgeConjecture.EtaleCohomology.freeSections_comp,
      `HodgeConjecture.EtaleCohomology.point_cover_id,
      `HodgeConjecture.EtaleCohomology.point_surjective,
      `HodgeConjecture.EtaleCohomology.point_projective,
      `HodgeConjecture.EtaleCohomology.point_subsingleton,
      `HodgeConjecture.QuadricBettiEtale.comparison,
      `HodgeConjecture.QuadricBettiEtale.comparison_apply,
      `HodgeConjecture.QuadricBettiEtale.comparison_first,
      `HodgeConjecture.QuadricBettiEtale.comparison_second,
      `HodgeConjecture.QuadricBettiEtale.comparison_delta,
      `HodgeConjecture.QuadricBettiEtale.comparison_swap,
      `HodgeConjecture.QuadricBettiEtale.restrict_comparison,
      `HodgeConjecture.QuadricBettiEtale.preimage_kernel,
      `HodgeConjecture.QuadricEtale.Line,
      `HodgeConjecture.QuadricEtale.Surface,
      `HodgeConjecture.QuadricEtale.first,
      `HodgeConjecture.QuadricEtale.second,
      `HodgeConjecture.QuadricEtale.restrict,
      `HodgeConjecture.QuadricEtale.swap,
      `HodgeConjecture.QuadricEtale.aVanishingCycle,
      `HodgeConjecture.QuadricEtale.rulings,
      `HodgeConjecture.QuadricEtale.restrict_first,
      `HodgeConjecture.QuadricEtale.restrict_second,
      `HodgeConjecture.QuadricEtale.swap_first,
      `HodgeConjecture.QuadricEtale.swap_second,
      `HodgeConjecture.QuadricEtale.involutive,
      `HodgeConjecture.QuadricEtale.restrict_swap,
      `HodgeConjecture.QuadricEtale.difference_first,
      `HodgeConjecture.QuadricEtale.restrict_aVanishingCycle,
      `HodgeConjecture.QuadricEtale.swap_aVanishingCycle,
      `HodgeConjecture.QuadricEtale.image_le_kernel,
      `HodgeConjecture.QuadricEtale.signed_le_image,
      `HodgeConjecture.QuadricEtale.ruling_kernel,
      `HodgeConjecture.QuadricEtale.signed_kernel,
      `HodgeConjecture.QuadricEtale.image_eq_kernel_iff,
      `HodgeConjecture.QuadricEtale.kernel_eq_signed_iff,
      `HodgeConjecture.QuadricEtale.signedProjector,
      `HodgeConjecture.QuadricEtale.signedProjector_apply,
      `HodgeConjecture.QuadricEtale.signedProjector_signed,
      `HodgeConjecture.QuadricEtale.signedProjector_idempotent,
      `HodgeConjecture.QuadricEtale.signedProjector_range,
      `HodgeConjecture.QuadricEtale.restrict_signedProjector,
      `HodgeConjecture.QuadricEtale.signedProjector_swap,
      `HodgeConjecture.QuadricEtale.signedProjector_commute,
      `HodgeConjecture.QuadricEtale.signedProjector_eq_iff,
      `HodgeConjecture.QuadricEtale.signedProjector_of_bound,
      `HodgeConjecture.QuadricEtale.point,
      `HodgeConjecture.QuadricEtale.zero_pull,
      `HodgeConjecture.QuadricEtale.probe,
      `HodgeConjecture.QuadricEtale.probe_first,
      `HodgeConjecture.QuadricEtale.probe_second,
      `HodgeConjecture.QuadricEtale.probe_signed,
      `HodgeConjecture.QuadricEtale.signed_injective,
      `HodgeConjecture.QuadricEtale.signed_ne_zero,
      `HodgeConjecture.QuadricEtale.SizeBound,
      `HodgeConjecture.QuadricEtale.generated_of_bound,
      `HodgeConjecture.QuadricEtale.integral_reconstruct,
      `HodgeConjecture.QuadricEtale.reconstruct,
      `HodgeConjecture.QuadricEtale.kernel_of_generated,
      `HodgeConjecture.QuadricEtale.fixed_diagonal_of_bound,
      `HodgeConjecture.QuadricBettiEtale.Betti,
      `HodgeConjecture.QuadricBettiEtale.extended,
      `HodgeConjecture.QuadricBettiEtale.extended_tmul,
      `HodgeConjecture.QuadricBettiEtale.extended_delta,
      `HodgeConjecture.QuadricBettiEtale.extended_swap,
      `HodgeConjecture.QuadricBettiEtale.two_coordinates,
      `HodgeConjecture.QuadricBettiEtale.extended_injective,
      `HodgeConjecture.QuadricBettiEtale.extended_range,
      `HodgeConjecture.QuadricBettiEtale.rulingEquiv,
      `HodgeConjecture.QuadricBettiEtale.rulingEquiv_delta,
      `HodgeConjecture.QuadricTorsion.Generated,
      `HodgeConjecture.QuadricTorsion.sections_leftInverse,
      `HodgeConjecture.QuadricTorsion.generated_of_card,
      `HodgeConjecture.QuadricTorsion.reconstruct,
      `HodgeConjecture.QuadricEtale.LineCoordinates,
      `HodgeConjecture.QuadricEtale.generator,
      `HodgeConjecture.QuadricEtale.generator_ne_zero,
      `HodgeConjecture.QuadricEtale.signed_generator_ne_zero,
      `HodgeConjecture.QuadricEtale.signed_range,
      `HodgeConjecture.QuadricEtale.QuadricBound,
      `HodgeConjecture.QuadricEtale.sizeBound_of_coordinates,
      `HodgeConjecture.QuadricEtale.vanishing_line,
      `HodgeConjecture.EtaleTate.tower,
      `HodgeConjecture.EtaleTate.stage,
      `HodgeConjecture.EtaleTate.natural,
      `HodgeConjecture.EtaleTate.stage_id,
      `HodgeConjecture.EtaleTate.stage_comp,
      `HodgeConjecture.EtaleTate.integral,
      `HodgeConjecture.EtaleTate.integralPull,
      `HodgeConjecture.EtaleTate.integralPull_id,
      `HodgeConjecture.EtaleTate.integralPull_comp,
      `HodgeConjecture.EtaleTate.rational,
      `HodgeConjecture.EtaleTate.pull,
      `HodgeConjecture.EtaleTate.pull_id,
      `HodgeConjecture.EtaleTate.pull_comp,
      `HodgeConjecture.EtaleTate.pull_pull,
      `HodgeConjecture.EtaleTate.roots,
      `HodgeConjecture.EtaleTate.rootPower,
      `HodgeConjecture.EtaleTate.rootsTransition,
      `HodgeConjecture.EtaleTate.rootsPresheaf,
      `HodgeConjecture.EtaleTate.rootsPresheaf_killed,
      `HodgeConjecture.EtaleTate.mu,
      `HodgeConjecture.EtaleTate.transition,
      `HodgeConjecture.EtaleTate.mu_killed] do
    unless (env.find? declaration).isSome do
      throwError "Missing declaration {declaration}"
    let axioms ← Lean.collectAxioms declaration
    for axiomName in axioms.toList do
      unless permitted.contains axiomName do
        throwError "Unexpected axiom {axiomName} in {declaration}"
    logInfo m!"PASS {declaration} with {axioms.toList}"
  -- Fail closed if imported project proofs are unavailable to the traversal.
  for imported in env.header.modules do
    if (`HodgeConjecture).isPrefixOf imported.module then
      unless imported.importAll && imported.hasData do
        throwError "Private bodies unavailable for {imported.module}"
  let forbidden : List Name := [
      `HodgeConjecture.ProjectiveLineProductBetti.classes_span_of_coordinateProbe_injective,
      `HodgeConjecture.ProjectiveLineProductBetti.classes_span_of_mayer_vietoris,
      `HodgeConjecture.ProjectiveLineProductBetti.classes_span_of_local_cover,
      `HodgeConjecture.ProjectiveLineProductAlmostSpanning.classes_span_of_overlapH1_generated,
      `HodgeConjecture.ProjectiveLineProductSpanning.classes_span,
      `HodgeConjecture.ProjectiveLineProductSpanning.coordinateSection_surjective,
      `HodgeConjecture.ProjectiveLineProductSpanning.coordinateProbe_injective,
      `HodgeConjecture.ProjectiveLineProductSpanning.coordinateEquiv,
      `HodgeConjecture.ProjectiveLineProductGraph.test_eq,
      `HodgeConjecture.ProjectiveLineProductGraph.graph_tests_injective,
      `HodgeConjecture.ProjectiveLineProductGraph.diagonal_kernel_iff,
      `HodgeConjecture.ProjectiveLineProductChowFiberRealization.fiberBettiRealization_surjective,
      `HodgeConjecture.ProjectiveLineProductChowFiberRealization.ordinaryChowCycleClass_surjective,
      `HodgeConjecture.ProjectiveLineProductChowFiberRealization.ordinaryChowCycleClass_injective,
      `HodgeConjecture.ProjectiveLineProductChowFiberRealization.ordinaryChowBettiEquiv,
      `HodgeConjecture.QuadricRulingHomology.rulings]
  for d in forbidden do
    unless (env.find? d).isSome do throwError "Unknown dependency exclusion {d}"
  let checks : List (Name × List Name) := [
    (`HodgeConjecture.QuadricEtale.normalizedCycle_ne_zero,
      [`HodgeConjecture.EtaleLine.hyperplane_order,
       `HodgeConjecture.EtaleLine.affine_pid,
       `HodgeConjecture.EtaleTate.UnitDescent.exists_unit_of_cocycle_ufd,
       `HodgeConjecture.EtaleTate.kummerSequence_exact,
       `HodgeConjecture.EtaleAdic.Tower.one_tmul_ne_zero]),
    (`HodgeConjecture.QuadricEtale.normalized_vanishing_line,
      [`HodgeConjecture.QuadricEtale.lineBound_of_quadric,
       `HodgeConjecture.QuadricTorsion.sections_leftInverse,
       `HodgeConjecture.EtaleLine.coordinates_symm_one]),
    (`HodgeConjecture.QuadricEtale.normalized_vanishing_line_of_prime,
      [`HodgeConjecture.EtaleTate.rootsSequence_exact,
       `HodgeConjecture.EtaleTate.smallH_bound,
       `HodgeConjecture.QuadricEtale.normalized_vanishing_line]),
    (`HodgeConjecture.EtaleRuling.normalized_vanishing_line_of_collision,
      [`HodgeConjecture.EtaleRuling.chartZero_iff,
       `HodgeConjecture.EtaleRuling.collision_iff_graph,
       `HodgeConjecture.EtaleRuling.chart_transport,
       `HodgeConjecture.EtalePair.boundary_injective,
       `HodgeConjecture.EtaleTate.kummerUnits_surjective,
       `HodgeConjecture.EtaleLine.affine_ufd,
       `HodgeConjecture.QuadricEtale.normalized_vanishing_line_of_prime]),
    (`HodgeConjecture.EtaleRuling.primeBound_of_plane_torsion_free,
      [`HodgeConjecture.EtaleRuling.primeBound_iff_residualCollision,
       `HodgeConjecture.EtaleRuling.plane_units_first,
       `HodgeConjecture.EtaleTate.exists_kummerObstruction_iff,
       `HodgeConjecture.EtaleTate.kummerObstruction_zero_iff]),
    (`HodgeConjecture.EtaleRuling.integralCycle_clutch,
      [`HodgeConjecture.EtaleRuling.integralHyperplane_clutch,
       `HodgeConjecture.EtaleRuling.kummer_clutch,
       `HodgeConjecture.EtaleTate.kummer_precomp,
       `HodgeConjecture.EtaleTate.kummer_of_quotient,
       `HodgeConjecture.EtaleTate.kummerUnits_of_quotient,
       `HodgeConjecture.EtaleTate.bigKummer_exact,
       `HodgeConjecture.EtaleTate.restrict_quotientToUnits,
       `HodgeConjecture.EtaleCohomology.bigSmall_boundary,
       `HodgeConjecture.EtaleCohomology.bigSmall_freeSections,
       `CategoryTheory.Abelian.Ext.comp_assoc_of_second_deg_zero]),
    (`HodgeConjecture.EtaleRuling.rational_signed_iff,
      [`HodgeConjecture.EtaleRuling.clear_chart_denominators,
       `HodgeConjecture.EtaleRuling.integral_signed_iff,
       `HodgeConjecture.EtaleAdic.Tower.existsUnique_multiple,
       `HodgeConjecture.EtaleRuling.signedKummerAt_iff,
       `HodgeConjecture.EtaleRuling.chart_bound,
       `HodgeConjecture.EtaleRuling.detect_torsion,
       `HodgeConjecture.EtaleRuling.range_kummerPair,
       `HodgeConjecture.EtaleLine.hyperplane_mem_lineKernel,
       `HodgeConjecture.EtaleLine.hyperplane_order,
       `HodgeConjecture.EtaleTate.kummerObstruction_natural,
       `HodgeConjecture.EtaleCohomology.bigSmall_natural]),
    (`HodgeConjecture.QuadricSpecialization.sp_kernel,
      [`HodgeConjecture.QuadricSpecialization.sp_zero_iff,
       `HodgeConjecture.QuadricRulingHomology.evaluation_vanishingCycle]),
    (`HodgeConjecture.QuadricResidualTransport.betti_image,
      [`HodgeConjecture.QuadricResidualProbe.chow, `HodgeConjecture.QuadricRulingPush.realize_push]),
    (`HodgeConjecture.QuadricResidualTransport.bettiEquiv_symm,
      [`HodgeConjecture.QuadricResidualTransport.alg_range,
       `HodgeConjecture.QuadricResidualSupport.anti_chart_zero]),
    (`HodgeConjecture.QuadricCoverage.homology_split,
      [`HodgeConjecture.SingularSpecialization.cover_iff_pullback,
       `HodgeConjecture.QuadricSpecialization.cone_image,
       `HodgeConjecture.QuadricResidualSupport.graph_kernel_span]),
    (`HodgeConjecture.QuadricCoverage.algebraic,
      [`HodgeConjecture.QuadricCoverage.sum_algebraic,
       `HodgeConjecture.QuadricResidualSupport.graph_kernel_span,
       `HodgeConjecture.QuadricResidualProbe.chow]),
    (`HodgeConjecture.QuadricCommonFixed.homology_fixed,
      [`HodgeConjecture.SingularSpecialization.common_fixed_iff,
       `HodgeConjecture.QuadricCommonFixed.monodromy_from_chart,
       `HodgeConjecture.QuadricSpecialization.cone_image]),
    (`HodgeConjecture.QuadricCommonFixed.target,
      [`HodgeConjecture.QuadricCommonFixed.betti_fixed,
       `HodgeConjecture.QuadricCommonFixed.monodromy_from_chart,
       `HodgeConjecture.QuadricResidualProbe.sign_from_chart,
       `HodgeConjecture.CommonFixed.variations_le_range,
       `HodgeConjecture.GeometricHodge.at_of_reachable_variations,
       `HodgeConjecture.QuadricRulingPush.realize_push]),
    (`HodgeConjecture.QuadricRestricted.corrected_vanishes,
      [`HodgeConjecture.QuadricRestricted.correct_eq_sign,
       `HodgeConjecture.QuadricCoverage.remainder,
       `HodgeConjecture.QuadricResidualProbe.chow])]
  for (endpoint, required) in checks do
    let deps := HodgeConjecture.Research.declarationDependencies env endpoint
    for d in required do
      unless deps.contains d do throwError "Missing dependency {d} for {endpoint}"
    if endpoint == `HodgeConjecture.EtaleRuling.integralCycle_clutch then
      for d in [`HodgeConjecture.EtaleRuling.lineKernel_card,
          `HodgeConjecture.EtaleRuling.kummerChart,
          `HodgeConjecture.EtaleRuling.range_signedKummer,
          `HodgeConjecture.EtaleLine.hyperplane_order] do
        unless (env.find? d).isSome do throwError "Unknown declaration {d}"
        if deps.contains d then throwError "Unexpected counting dependency {d} for {endpoint}"
    if endpoint == `HodgeConjecture.EtaleRuling.rational_signed_iff ||
        endpoint == `HodgeConjecture.EtaleRuling.integralCycle_clutch then
      for d in [`HodgeConjecture.QuadricEtale.PrimeQuadricBound,
          `HodgeConjecture.QuadricEtale.SmallQuadricBound,
          `HodgeConjecture.QuadricEtale.QuadricBound,
          `HodgeConjecture.EtaleLine.LineBound] do
        unless (env.find? d).isSome do throwError "Unknown bound {d}"
        if deps.contains d then throwError "Unexpected order bound {d} for {endpoint}"
    for d in forbidden do
      if deps.contains d then throwError "Unexpected dependency {d} for {endpoint}"
    logInfo m!"Verified proof dependencies for {endpoint}"

end
