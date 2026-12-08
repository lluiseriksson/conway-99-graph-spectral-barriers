import Lake
open Lake DSL

package conway99 where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib Conway99Spectral where
  srcDir := "lean"

@[default_target]
lean_lib Conway99Certs where
  srcDir := "lean"
