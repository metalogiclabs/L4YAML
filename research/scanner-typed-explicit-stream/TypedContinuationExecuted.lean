import TypedContinuationLaw
import L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
set_option autoImplicit false
namespace TypedContinuationExecuted

def input : String := "---\n---\n"
def start : SurfPos := ⟨input.toList,0⟩
def afterFirstMarker : SurfPos := ⟨['\n','-','-','-','\n'],3⟩
def second : SurfPos := ⟨['-','-','-','\n'],0⟩
def afterSecondMarker : SurfPos := ⟨['\n'],3⟩
def ending : SurfPos := ⟨[],0⟩

lemma newline_comments (rest : List Char) (column : Nat) : SSLComments ⟨'\n'::rest,column⟩ ⟨rest,0⟩ :=
  .withComment _ ⟨rest,0⟩ _ (.noSep _ _ (.break _ _ (SBBreak.lf rest column))) (.nil _)

lemma firstDoc : TLExplicitDocument start second [.beginDocument] :=
  .withContent start afterFirstMarker second [] (SCDirectivesEnd.mk _)
    (TAlt.right _ _ _ (TSeq.mk _ afterFirstMarker _ [] [] ⟨GEps.mk _,rfl⟩ ⟨newline_comments _ 3,rfl⟩))
lemma secondDoc : TLExplicitDocument second ending [.beginDocument] :=
  .withContent second afterSecondMarker ending [] (SCDirectivesEnd.mk _)
    (TAlt.right _ _ _ (TSeq.mk _ afterSecondMarker _ [] [] ⟨GEps.mk _,rfl⟩ ⟨newline_comments _ 3,rfl⟩))
lemma firstStream : TLYamlStream start second [.beginDocument] := by
  simpa only [List.append_nil] using TLYamlStream.single start start second second [.beginDocument] []
    (.nil _) (.some _ _ _ (.explicit _ _ _ firstDoc)) (.nil _)

/-- The valid two-document stream uses the typed constructor, not a bare
    document append. Feeds the scanner-trace whole-input boundary. -/
lemma twoDocTrace : TraceOf input [.beginDocument,.beginDocument] := by
  refine ⟨0,?_⟩
  simpa only [start,ending,List.append_nil,List.singleton_append] using
    TLYamlStream.explicitContinue start second second ending ending [.beginDocument] [.beginDocument] []
      firstStream (.nil _) (.some _ _ _ secondDoc) (.nil _)

lemma actual_events : ((scan input).toOption.map tokenEvents) = some [.beginDocument,.beginDocument] := by native_decide
lemma actual_trace (tokens : Array (Positioned YamlToken)) (scanned : scan input = .ok tokens) :
    TraceOf input (tokenEvents tokens) := by
  have observed := actual_events
  rw [scanned] at observed
  simp only [Except.toOption,Option.map_some,Option.some.injEq] at observed
  rw [observed]
  exact twoDocTrace
lemma accepted : (parseYaml input).isOk = true := by native_decide
end TypedContinuationExecuted
