module

public import Closure.PlanarDirectionDiscovery
public import Closure.PlanarPrimitiveExistence
public import Closure.TangentGenerated

@[expose] public section

/-!
# Completeness of certified invariant-direction discovery

Every nonzero primitive rational polynomial direction normalized by the input
algebra has a finite accepted certificate. Consequently fair bounded search
eventually succeeds exactly when such a direction exists. This is an
existence-conditional statement: it does not claim a universal stopping bound.
-/

namespace Closure.PlanarDirectionDiscovery

open Closure.Generic
open Closure.PlanarPolynomial (FieldData)

noncomputable section

/-- The fair finite-prefix search eventually succeeds exactly when a suitable
polynomial direction exists; there is no external certificate assumption. -/
theorem exists_search_iff_exists_direction (ds : List FieldData) :
    (∃ limit c, search ds limit = some c) ↔ ∃ V, ValidDirection ds V :=
  exists_search_iff_exists_direction_of_certificate_complete
    PlanarPrimitiveCertificate.check_complete ds

/-- Any mathematically existing suitable direction guarantees eventual success. -/
theorem search_complete (ds : List FieldData) {V : PolyDer ℚ}
    (hV : ValidDirection ds V) : ∃ limit c, search ds limit = some c :=
  (exists_search_iff_exists_direction ds).mpr ⟨V,hV⟩

/-- The infinite, generically abelian rank-two branch from the paper supplies
the direction whose finite certificate is eventually found by the search. -/
theorem abelian_generic_eventual_discovery (ds : List FieldData)
    (hA : ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds))
    {D E : PolyDer ℚ} (hDA : D ∈ PlanarPolynomialClosure.generated ds)
    (hEA : E ∈ PlanarPolynomialClosure.generated ds)
    (hdet : polynomialDeterminant D E ≠ 0)
    (habelian : HigherAbelian (genericAlgebra (PlanarPolynomialClosure.generated ds))) :
    ∃ limit c, search ds limit = some c :=
  (exists_search_iff_exists_direction ds).mpr
    (Tangent.abelian_generic_normalizedBy _ hA hDA hEA hdet habelian)

end
end Closure.PlanarDirectionDiscovery
