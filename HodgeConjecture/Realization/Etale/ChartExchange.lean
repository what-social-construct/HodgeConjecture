module

public import HodgeConjecture.Realization.Etale.ProductCover

/-!
# Chart exchange on the glued projective line

The Laurent transition is its own inverse. Exchanging the two
inclusions on the affine charts defines a global involution over ℂ.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology CategoryTheory.Limits
open EtaleLine


def chartMap (i : Bool) : Chart ⟶ line :=
  if i then projectiveLineYChart ℂ else projectiveLineXChart ℂ

theorem reverse_transition :
    projectiveLinePuncturedChart ℂ ≫ projectiveLineYChart ℂ =
      (projectiveLineInversionIso ℂ).hom ≫ projectiveLinePuncturedChart ℂ ≫
        projectiveLineXChart ℂ := by
  rw [show (projectiveLineInversionIso ℂ).hom = (projectiveLineInversionIso ℂ).inv by rfl,
    projectiveLineOverlap_compat, Iso.inv_hom_id_assoc]

def exchangeData :
    {f : line ⟶ line // ∀ i : (projectiveLineGluingData ℂ).J,
      (projectiveLineGluingData ℂ).ι i ≫ f = chartMap (!i.down)} := by
  let D := projectiveLineGluingData ℂ
  refine ⟨Multicoequalizer.desc D.toGlueData.diagram _
    (fun i ↦ chartMap (!i.down)) ?_,
    fun i ↦ Multicoequalizer.π_desc (I := D.toGlueData.diagram) _ _ _ i⟩
  rintro ⟨⟨i⟩, ⟨j⟩⟩
  change D.f ⟨i⟩ ⟨j⟩ ≫ chartMap (!i) =
    D.t ⟨i⟩ ⟨j⟩ ≫ D.f ⟨j⟩ ⟨i⟩ ≫ chartMap (!j)
  cases i <;> cases j
  · simp [D, projectiveLineGluingData, CategoryTheory.GlueData.ofGlueData',
      CategoryTheory.GlueData'.f', projectiveLineGluingData']
  · simpa [D, projectiveLineGluingData, CategoryTheory.GlueData.ofGlueData',
      CategoryTheory.GlueData'.f', projectiveLineGluingData', chartMap,
      CategoryTheory.eqToHom_refl, CategoryTheory.eqToHom_comp_iff] using reverse_transition
  · simpa [D, projectiveLineGluingData, CategoryTheory.GlueData.ofGlueData',
      CategoryTheory.GlueData'.f', projectiveLineGluingData', chartMap,
      CategoryTheory.eqToHom_refl, CategoryTheory.eqToHom_comp_iff] using!
        projectiveLineOverlap_compat ℂ
  · simp [D, projectiveLineGluingData, CategoryTheory.GlueData.ofGlueData',
      CategoryTheory.GlueData'.f', projectiveLineGluingData']

def chartExchange : line ⟶ line := exchangeData.val

@[reassoc]
theorem chart_exchange (i : Bool) : chartMap i ≫ chartExchange = chartMap (!i) := by
  cases i
  · exact exchangeData.property (projectiveLineXIndex ℂ)
  · exact exchangeData.property (projectiveLineYIndex ℂ)

theorem chartExchange_involutive : chartExchange ≫ chartExchange = 𝟙 line := by
  apply (projectiveLineOpenCover ℂ).hom_ext
  rintro ⟨i⟩
  have h : chartMap i ≫ chartExchange ≫ chartExchange = chartMap i ≫ 𝟙 line := by
    rw [chart_exchange_assoc, chart_exchange, Bool.not_not, Category.comp_id]
  cases i <;> exact h

theorem chartExchange_over : chartExchange ≫ pL = pL := by
  apply (projectiveLineOpenCover ℂ).hom_ext
  rintro ⟨i⟩
  have hp (k : Bool) : chartMap k ≫ pL = pA := by
    cases k
    · exact projectiveLineXChart_comp_structureMorphism ℂ
    · exact projectiveLineYChart_comp_structureMorphism ℂ
  have h : chartMap i ≫ chartExchange ≫ pL = chartMap i ≫ pL := by
    rw [chart_exchange_assoc, hp, hp]
  cases i <;> exact h

theorem chart_transport (i : Bool) :
    ∃ f : line ⟶ line, chartMap false ≫ f = chartMap i ∧ f ≫ pL = pL := by
  cases i
  · exact ⟨𝟙 _, Category.comp_id _, Category.id_comp _⟩
  · exact ⟨chartExchange, chart_exchange false, chartExchange_over⟩

end HodgeConjecture.EtaleRuling
