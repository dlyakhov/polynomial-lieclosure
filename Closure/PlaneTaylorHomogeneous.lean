module

public import Closure.PlaneTaylor
public import Closure.PlaneLocalDichotomy

@[expose] public section

/-!
# Faithful homogeneous representatives of actual Taylor heads
-/

namespace Closure.Plane

noncomputable section

/-- Every nonzero Taylor head of degree at least two is a genuine homogeneous
polynomial field in the chart representation used by the local dichotomy. -/
theorem HasLeading.exists_homogeneousField {D H : PlaneDerivation} {m : ℕ}
    (h : HasLeading D (m + 1) H) (hm : 0 < m) :
    ∃ F : HomogeneousField, F.val.mu = m ∧ F.val.toDerivation = H := by
  let F : HomogeneousField :=
    ⟨ChartField.fromDerivation H m hm h.2.2 (h.homogeneous 0) (h.homogeneous 1),
      ChartField.fromDerivation_polynomial H m hm h.2.2
        (h.homogeneous 0) (h.homogeneous 1)⟩
  exact ⟨F, rfl, ChartField.fromDerivation_toDerivation H m hm h.2.2
    (h.homogeneous 0) (h.homogeneous 1)⟩

theorem exists_homogeneousField_leadingPart {D : PlaneDerivation}
    (hD : D ≠ 0) (horder : 2 ≤ leadingOrder D) :
    ∃ F : HomogeneousField,
      F.val.mu + 1 = leadingOrder D ∧ F.val.toDerivation = leadingPart D := by
  have hlead := hasLeading_order hD
  have hdegree : leadingOrder D - 1 + 1 = leadingOrder D := by omega
  have hlead' : HasLeading D (leadingOrder D - 1 + 1) (leadingPart D) := by
    rwa [hdegree]
  obtain ⟨F, hm, hF⟩ := hlead'.exists_homogeneousField (by omega)
  exact ⟨F, by rw [hm]; exact hdegree, hF⟩

end
end Closure.Plane
