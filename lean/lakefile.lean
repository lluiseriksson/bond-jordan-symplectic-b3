import Lake
open Lake DSL

package «BondJordanB3» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib «BondJordanB3» where
  roots := #[`BondJordanB3]

lean_lib «AuditAxioms» where
  roots := #[`AuditAxioms]
