module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Projection

/-!
# Transport of a projected summand under realization

Write `P` for the algebraic operator, `Q` for the realization projector and
`cl` for the cycle map. Only `Q` needs to be idempotent. The image comparison,
the specialization test and uniqueness of lifts are separate statements.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.ResidualTransport

open LinearMap

variable {R A V W : Type*} [Ring R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {P : Module.End R A} {Q : Module.End R V} {cl : A →ₗ[R] V}

/-- Specialization kills the projected part and is injective on its complement. -/
theorem ker_eq_range_iff (hQ : IsIdempotentElem Q) (sp : V →ₗ[R] W) :
    ker sp = range Q ↔ sp.comp Q = 0 ∧ Function.Injective (sp.domRestrict (ker Q)) := by
  rw [← range_le_ker_iff, injective_domRestrict_iff]
  constructor
  · intro h
    rw [h]
    exact ⟨le_rfl, (LinearMap.IsIdempotentElem.isCompl hQ).symm.disjoint⟩
  · rintro ⟨hk, hd⟩
    refine le_antisymm (fun x hx ↦ ?_) hk
    have hz : x - Q x = 0 := by
      apply Submodule.disjoint_def.mp hd
      · rw [mem_ker, map_sub, sub_eq_zero]
        exact (LinearMap.congr_fun hQ x).symm
      · exact (ker sp).sub_mem hx (hk ⟨x, rfl⟩)
    exact ⟨x, (sub_eq_zero.mp hz).symm⟩

/-- The square alone identifies the image with the algebraic part of the summand. -/
theorem map_range (hQ : IsIdempotentElem Q) (h : ∀ a, cl (P a) = Q (cl a)) :
    (range P).map cl = range Q ⊓ range cl := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨⟨cl a, (h a).symm⟩, ⟨P a, rfl⟩⟩
  · rintro _ ⟨hy, ⟨a, rfl⟩⟩
    exact ⟨P a, ⟨a, rfl⟩, (h a).trans ((LinearMap.IsIdempotentElem.mem_range_iff hQ).mp hy)⟩

theorem range_eq_map_iff (hQ : IsIdempotentElem Q) (h : ∀ a, cl (P a) = Q (cl a)) :
    range Q = (range P).map cl ↔ range Q ≤ range cl := by
  rw [map_range hQ h, eq_comm, inf_eq_left]

/-- Equivalently, finding a cycle modulo the complementary kernel suffices.
This version does not require idempotence. -/
theorem range_eq_map_iff_sup (h : ∀ a, cl (P a) = Q (cl a)) :
    range Q = (range P).map cl ↔ range cl ⊔ ker Q = ⊤ := by
  have e : cl.comp P = Q.comp cl := LinearMap.ext h
  rw [← range_comp, e, range_comp, eq_comm, Submodule.map_eq_range_iff, codisjoint_iff]

/-- Exact conditions for the three submodules to coincide. -/
theorem vanishing_iff (hQ : IsIdempotentElem Q) (h : ∀ a, cl (P a) = Q (cl a))
    (sp : V →ₗ[R] W) :
    (ker sp = range Q ∧ range Q = (range P).map cl) ↔
      sp.comp Q = 0 ∧ Function.Injective (sp.domRestrict (ker Q)) ∧ range Q ≤ range cl := by
  rw [ker_eq_range_iff hQ, range_eq_map_iff hQ h, and_assoc]

/-- After identifying the geometric kernel, the remaining obstruction is
the quotient map modulo cycle classes applied to the projected part. -/
theorem ker_eq_map_iff (hQ : IsIdempotentElem Q) (h : ∀ a, cl (P a) = Q (cl a))
    {sp : V →ₗ[R] W} (hsp : ker sp = range Q) :
    ker sp = (range P).map cl ↔ (range cl).mkQ.comp Q = 0 := by
  rw [hsp, range_eq_map_iff hQ h, ← range_le_ker_iff, Submodule.ker_mkQ]

/-- The cycle map between the two images. -/
def onRange (h : ∀ a, cl (P a) = Q (cl a)) : range P →ₗ[R] range Q :=
  cl.restrict (by
    rintro _ ⟨a, rfl⟩
    exact ⟨cl a, (h a).symm⟩)

theorem onRange_surjective_iff (hQ : IsIdempotentElem Q) (h : ∀ a, cl (P a) = Q (cl a)) :
    Function.Surjective (onRange h) ↔ range Q ≤ range cl := by
  constructor
  · intro hs v hv
    obtain ⟨a, ha⟩ := hs ⟨v, hv⟩
    exact ⟨a.val, congrArg Subtype.val ha⟩
  · intro hcov v
    obtain ⟨a, ha⟩ := hcov v.property
    refine ⟨⟨P a, a, rfl⟩, Subtype.ext ?_⟩
    change cl (P a) = v.val
    rw [h, ha]
    exact (LinearMap.IsIdempotentElem.mem_range_iff hQ).mp v.property

theorem onRange_injective_iff (h : ∀ a, cl (P a) = Q (cl a)) :
    Function.Injective (onRange h) ↔ Disjoint (range P) (ker cl) :=
  injective_restrict_iff _

/-- If lifts exist, they are canonical modulo the kernel on the projected cycles. -/
def quotientEquiv (hQ : IsIdempotentElem Q) (h : ∀ a, cl (P a) = Q (cl a))
    (hcov : range Q ≤ range cl) : (range P ⧸ ker (onRange h)) ≃ₗ[R] range Q :=
  (onRange h).quotKerEquivOfSurjective ((onRange_surjective_iff hQ h).mpr hcov)

/-- The cycle map itself is an equivalence when projected lifts are unique. -/
def equiv (hQ : IsIdempotentElem Q) (h : ∀ a, cl (P a) = Q (cl a))
    (hcov : range Q ≤ range cl) (hinj : Disjoint (range P) (ker cl)) :
    range P ≃ₗ[R] range Q :=
  LinearEquiv.ofBijective (onRange h)
    ⟨(onRange_injective_iff h).mpr hinj, (onRange_surjective_iff hQ h).mpr hcov⟩

section Coverage

variable {B E D : Submodule R V}

/-- Covering the target modulo known classes is an inclusion in the quotient. -/
theorem map_mkQ_le_iff : E.map B.mkQ ≤ D.map B.mkQ ↔ E ≤ B ⊔ D := by
  rw [Submodule.map_le_iff_le_comap, Submodule.comap_map_mkQ]

/-- Equality in the quotient takes both directions of coverage. -/
theorem map_mkQ_eq_iff :
    E.map B.mkQ = D.map B.mkQ ↔ E ≤ B ⊔ D ∧ D ≤ B ⊔ E := by
  rw [le_antisymm_iff, map_mkQ_le_iff, map_mkQ_le_iff]

/-- If known classes have the target type, coverage gives equality after
intersecting the residual image with the target. -/
theorem cover_iff_eq_sup_inf (hb : B ≤ E) :
    E ≤ B ⊔ D ↔ E = B ⊔ (D ⊓ E) := by
  rw [← sup_inf_assoc_of_le D hb, eq_comm, inf_eq_right]

/-- Under one cover, test just those residuals with target image modulo B. -/
theorem le_iff_inf_le_of_cover (hc : E ≤ B ⊔ D) :
    E ≤ B ↔ D ⊓ (B ⊔ E) ≤ B := by
  have hs := (cover_iff_eq_sup_inf (B := B) (E := B ⊔ E) le_sup_left).mp
    (sup_le le_sup_left hc)
  exact ⟨fun h ↦ inf_le_right.trans (sup_le le_rfl h),
    fun h ↦ le_sup_right.trans (hs.le.trans (sup_le le_rfl h))⟩

/-- The reverse cover permits testing the entire residual image. -/
theorem le_iff_of_mutual_cover (hc : E ≤ B ⊔ D) (hr : D ≤ B ⊔ E) :
    E ≤ B ↔ D ≤ B := by
  rw [le_iff_inf_le_of_cover hc, inf_eq_left.mpr hr]

end Coverage

/-- A family of specialization kernels covers a target modulo cycles.
When the reverse inclusions also hold, realization of the target is
equivalent to realization of every projected kernel. The index may be empty. -/
theorem le_range_iff_projected_kernels {ι : Type*} {F : ι → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    {E : Submodule R V} {S : ∀ i, V →ₗ[R] F i}
    {p : ι → Module.End R A} {q : ι → Module.End R V}
    (hc : E ≤ range cl ⊔ ⨆ i, ker (S i))
    (hr : ∀ i, ker (S i) ≤ range cl ⊔ E)
    (hker : ∀ i, ker (S i) = range (q i))
    (hq : ∀ i, IsIdempotentElem (q i))
    (h : ∀ i a, cl (p i a) = q i (cl a)) :
    E ≤ range cl ↔ ∀ i, ker (S i) = (range (p i)).map cl := by
  rw [le_iff_of_mutual_cover hc (iSup_le hr), iSup_le_iff]
  exact forall_congr' fun i ↦ by
    rw [hker i, range_eq_map_iff (hq i) (h i)]

end HodgeConjecture.ResidualTransport
