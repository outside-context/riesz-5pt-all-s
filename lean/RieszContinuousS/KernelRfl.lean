import Lean.Elab.Command

/-!
# RieszContinuousS.KernelRfl

Pure kernel `Eq.refl true` command elaborator (`#kernel_rfl`), submitting `@Eq.refl Bool true`
directly to the Lean kernel via `addDecl (.thmDecl ...)` with `0` `native_decide` and `0`
`Lean.ofReduceBool`.
-/

namespace RieszContinuousS.KernelRfl

open Lean Elab Command in
elab "#kernel_rfl " name:ident " : " ty:term : command => do
  let tyExpr ← liftTermElabM do
    let e ← Term.elabType ty
    instantiateMVars e
  let pf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  liftCoreM <| addDecl <| .thmDecl {
    name := (← getCurrNamespace) ++ name.getId
    levelParams := []
    type := tyExpr
    value := pf
  }

end RieszContinuousS.KernelRfl
