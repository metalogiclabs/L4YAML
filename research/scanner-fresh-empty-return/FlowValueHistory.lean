import MapHistoryAdvance
import ClosedFlowImplicitKey
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.PreprocessIndentStable
set_option autoImplicit false
namespace FreshEmptyReturn

/-- Close an actual flow VALUE into the retained map's entry history.
    This uses flowOut directly, without converting that value to a key.
    Both histories keep their original first position and ordered events. -/
lemma complete_value_history {base key colon slot ending line next first : SurfPos}
    {sc target : ScannerState} {row : Fin target.indents.size} {n : Nat}
    {prior past keyEvents : List Event}
    (closed : ClosedFlowAt base prior sc) (corr : ScannerSurfCorr sc ending)
    (bound : n+1 ≤ minContentIndentOf sc)
    (oldKey : TImplicitKey key colon keyEvents) (token : GLit ':' colon slot)
    (separation : SSeparate (n+1) .flowOut slot base)
    (comments : SSLComments ending line) (indent : SIndent n line next)
    (widthEq : width target row = n)
    (historyS : MapPrefix target row first key)
    (historyT : TMapPrefix n first key past) :
    ∃ valueEvents, MapPrefix target row first next ∧
      TMapPrefix n first next (past ++ keyEvents ++ valueEvents) ∧
      goOut sc.tokens.toList [] = (prior ++ valueEvents,[]) := by
  obtain ⟨actual,valueEvents,actualCorr,content,coupling⟩ := closed
  have same : actual = ending := ScannerSurfCorr_unique actualCorr corr
  subst actual
  have value := content (n+1) bound
  have nodeT : TBlockNode (n+1) .blockOut slot line valueEvents :=
    .flowInBlock _ _ _ _ _ _ _ separation (.content _ _ _ _ _ value) comments
  have nodeS : SBlockNode (n+1) .blockOut slot line :=
    .flowInBlock _ _ _ _ _ _ separation (.content _ _ _ _ value.to_surface) comments
  have entryT : TBlockMapEntry n key line (keyEvents ++ valueEvents) :=
    .implicitKeyNode _ _ _ _ _ _ _ oldKey token nodeT
  have entryS : SBlockMapEntry n key line :=
    .implicitKeyNode _ _ _ _ _ oldKey.to_surface token nodeS
  refine ⟨valueEvents,?_,?_,coupling⟩
  · exact historyS.push (widthEq.symm ▸ entryS) (widthEq.symm ▸ indent)
  · simpa only [List.append_assoc] using historyT.push entryT indent
end FreshEmptyReturn
