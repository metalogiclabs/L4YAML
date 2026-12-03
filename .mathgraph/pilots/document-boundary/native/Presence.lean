import L4YAML.Proofs.Serialization.TraceOf.Converse
import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow

namespace TraceShapeWitness
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.TokenParser
open L4YAML.Proofs.TokenGrammar
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.Converse

def twoLines := "&a\n*a"
def flowSequence := "&a [*a]"
def events : List Event := [.defineAnchor "a", .useAlias "a"]
private def start : SurfPos := ⟨twoLines.toList, 0⟩
private def lineBreak : SurfPos := ⟨['\n', '*', 'a'], 2⟩
private def aliasStart : SurfPos := ⟨['*', 'a'], 0⟩
private def finish : SurfPos := ⟨[], 2⟩

private theorem anchorProperties : TCNsProperties 0 .flowOut start lineBreak [.defineAnchor "a"] := by
  have nameChar : isNsAnchorChar 'a' := by unfold isNsAnchorChar isNsChar; decide
  have anchor : SCNsAnchorProperty start lineBreak :=
    .mk _ 0 _ (.mk _ _ _ (.mk 'a' _ 1 nameChar) (.nil _))
      (gnot_of_head (by intro c r k h; cases h; unfold isNsAnchorChar isNsChar; decide))
  exact .anchorFirst _ _ _ [.defineAnchor "a"] [] ⟨anchor, rfl⟩ (.none _)

private theorem firstStream : TLYamlStream start aliasStart [.defineAnchor "a"] := by
  have first : TLAnyDocument start aliasStart [.defineAnchor "a"] :=
    .bare _ _ _ (.mk _ _ _ (.flowInBlock _ _ start start lineBreak aliasStart _
      (.inline _ _ _ (.startOfLine _)) (.propsEmpty _ _ _ _ _ anchorProperties)
      (.withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _))))
  exact .single start start aliasStart aliasStart [.defineAnchor "a"] []
    (.nil _) (.some _ _ _ first) (.nil _)

private theorem closeAlias {stop : SurfPos} (comments : SSLComments finish stop) :
    TLYamlStream start stop events := by
  have nameChar : isNsAnchorChar 'a' := by unfold isNsAnchorChar isNsChar; decide
  have alias : SCNsAliasNode aliasStart finish :=
    .mk _ 0 _ (.mk _ _ _ (.mk 'a' _ 1 nameChar) (.nil _))
      (gnot_of_head (by intro c r k h; cases h))
  have second : TLAnyDocument aliasStart stop [.useAlias "a"] :=
    .bare _ _ _ (.mk _ _ _ (.flowInBlock _ _ aliasStart aliasStart finish stop _
      (.inline _ _ _ (.startOfLine _)) (.alias _ _ _ _ _ ⟨alias, rfl⟩) comments))
  exact .implicitContinue start aliasStart aliasStart stop stop
    [.defineAnchor "a"] [.useAlias "a"] [] firstStream (.nil _) (.some _ _ _ second) (.nil _)

theorem grammarTrace : TraceOf twoLines events :=
  ⟨2, closeAlias (.withComment _ _ _ (.noSep _ _ (.eof _)) (.nil _))⟩

lemma positiveEvidence : ∃ ev, TraceOf "&a\n*a" ev := ⟨_, grammarTrace⟩
#print axioms positiveEvidence
end TraceShapeWitness
